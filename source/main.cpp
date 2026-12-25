#include <atomic>
#include <cmath>
#include <cstdarg>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <strings.h>
#include <ctime>
#include <sys/stat.h>
#include <switch.h>
#include <SDL.h>
#include <SDL_ttf.h>
#include <haze.h>

static const char *VERSION = "beta 0.9.1";  // cambiar tambien en el Makefile

struct Lectura { Result rc = 0; bool ok = false; };
static Lectura res(Result rc) { return { rc, R_SUCCEEDED(rc) }; }
static const double GB = 1024.0 * 1024 * 1024;  // como lo cuentan la consola y otras apps
struct Disco { Lectura l; s64 libre = 0, total = 0; };
struct Datos {
    Lectura carga_l, salud_l, soc_l, placa_l;
    u32 carga = 0;
    double salud = 0, saludExacta = 0;  // la exacta, sin redondear, es para el historial
    double saludSistema = 0;            // la que da la consola
    bool saludChip = false;             // la salud es la del chip; si no, la del sistema
    float soc = 0, placa = 0;
    Disco sd, interna;
    // Detalles de la bateria. Todo sale del medidor (chip MAX17050), menos el cargador, que lo dice el sistema
    Lectura temp_l, volt_l, chip_l, corriente_l, vent_l, carg_l;
    float tempBat = 0, voltaje = 0;                 // °C y V
    PsmChargerType cargador = PsmChargerType_Unconnected;
    float mahAhora = 0, mahLleno = 0, mahFabrica = 0, corriente = 0;  // mA: + cargando, - gastando
    int ventilador = 0;                             // 0 a 100
};
// Resultado de arrancar cada servicio
struct Servicios { Result psm = 0, ts = 0, ns = 0, i2c = 0, fan = 0; };
static char modeloTxt[40] = "Switch", versiones[104] = "";  // las dos lineas de la cabecera

// Codigo con el mismo formato que usa la Switch: 2XXX-XXXX
// Codigo propio (el modulo 511 no lo usa la consola): la lectura fue bien, pero el valor es imposible.
// ToolNx prefiere no enseñar un dato a enseñar uno falso.
static const Result RC_IMPOSIBLE = MAKERESULT(511, 1);
static Lectura resRango(Result rc, bool posible) { return res(R_SUCCEEDED(rc) && !posible ? RC_IMPOSIBLE : rc); }
static void codigo(char *out, size_t n, Result rc) {
    if (rc == RC_IMPOSIBLE) { snprintf(out, n, "valor imposible"); return; }
    snprintf(out, n, "%04u-%04u", 2000 + R_MODULE(rc), R_DESCRIPTION(rc));
}

// Firmware 10+ usa sesiones; antes se usa la llamada clasica
static Lectura leerTemp(TsLocation loc, TsDeviceCode code, float *out) {
    if (hosversionAtLeast(10,0,0)) {
        TsSession s;
        Result rc = tsOpenSession(&s, code);
        if (R_FAILED(rc)) return res(rc);
        rc = tsSessionGetTemperature(&s, out);
        tsSessionClose(&s);
        return resRango(rc, *out > -20 && *out < 120);
    }
    s32 t = 0;
    Result rc = tsGetTemperature(loc, &t);
    if (R_SUCCEEDED(rc)) *out = t;
    return resRango(rc, *out > -20 && *out < 120);
}

// Un registro del medidor de la bateria. Solo lee: manda el numero de registro y recibe dos bytes
static Result leerRegistro(I2cSession *s, u8 reg, u16 *out) {
    const u8 orden[] = { u8(0 | I2cTransactionOption_Start << 6), 1, reg, u8(1 | I2cTransactionOption_All << 6), 2 };
    return i2csessionExecuteCommandList(s, out, sizeof *out, orden, sizeof orden);
}
static void leerChip(const Servicios &sv, Datos &d) {
    I2cSession s;
    Result rc = sv.i2c;
    if (R_SUCCEEDED(rc)) rc = i2cOpenSession(&s, I2cDevice_Max17050);
    d.chip_l = d.corriente_l = d.temp_l = d.volt_l = res(rc);
    if (R_FAILED(rc)) return;
    u16 ahora = 0, lleno = 0, fabrica = 0, corriente = 0;
    rc = leerRegistro(&s, 0x05, &ahora);
    if (R_SUCCEEDED(rc)) rc = leerRegistro(&s, 0x10, &lleno);
    if (R_SUCCEEDED(rc)) rc = leerRegistro(&s, 0x18, &fabrica);
    d.mahAhora = ahora * 0.5f; d.mahLleno = lleno * 0.5f; d.mahFabrica = fabrica * 0.5f;  // de 0,5 en 0,5 mAh
    d.chip_l = resRango(rc, d.mahFabrica >= 1000 && d.mahFabrica <= 10000 && d.mahLleno > 0
                        && d.mahLleno < d.mahFabrica * 1.5f && d.mahAhora <= d.mahLleno * 1.2f);
    rc = leerRegistro(&s, 0x0B, &corriente);   // media de los ultimos segundos
    d.corriente = s16(corriente) * 0.15625f;
    d.corriente_l = resRango(rc, SDL_fabsf(d.corriente) < 5100);  // el tope que puede medir es 5120
    u16 temp = 0, volt = 0;
    rc = leerRegistro(&s, 0x08, &temp);
    d.tempBat = s16(temp) / 256.0f;
    d.temp_l = resRango(rc, d.tempBat > -20 && d.tempBat < 100);
    rc = leerRegistro(&s, 0x19, &volt);        // media, como la corriente
    d.voltaje = (volt >> 3) * 0.000625f;
    d.volt_l = resRango(rc, d.voltaje > 2 && d.voltaje < 5);
    i2csessionClose(&s);
}
// Solo se lee con la ventana del SoC abierta: hay programas que controlan el ventilador y dan problemas
// si otro lo consulta, asi que se le molesta lo minimo. Nunca se cambia su velocidad.
// Antes del firmware 7 esta orden devolvia otra cosa (la velocidad pedida), asi que ahi no se usa.
static void leerVentilador(const Servicios &sv, Datos &d) {
    FanController f;
    Result rc = hosversionAtLeast(7,0,0) ? sv.fan : MAKERESULT(Module_Libnx, LibnxError_IncompatSysVer);
    float v = 0;
    if (R_SUCCEEDED(rc)) rc = fanOpenController(&f, 0x3D000001);
    if (R_SUCCEEDED(rc)) {
        rc = fanControllerGetRotationSpeedLevel(&f, &v);
        fanControllerClose(&f);
    }
    d.ventilador = SDL_clamp(int(std::round(v * 100)), 0, 100);
    d.vent_l = resRango(rc, v >= 0 && v < 1.01f);
}
static Disco leerDisco(NcmStorageId id, Result init) {
    Disco d;
    Result rc = init;
    if (R_SUCCEEDED(rc)) rc = nsGetTotalSpaceSize(id, &d.total);
    if (R_SUCCEEDED(rc)) rc = nsGetFreeSpaceSize(id, &d.libre);
    d.l = resRango(rc, d.libre >= 0 && d.libre <= d.total);
    return d;
}

// Bateria y temperaturas: se leen cada segundo. Se redondean al numero que sale en pantalla,
// para que el color siempre coincida con la cifra (59,6 se ve como 60 y cuenta como 60).
static void leerSensores(const Servicios &sv, Datos &d) {
    d.carga_l = d.salud_l = res(sv.psm);
    if (R_SUCCEEDED(sv.psm)) {
        Result rc = psmGetBatteryChargePercentage(&d.carga);
        d.carga_l = resRango(rc, d.carga <= 100);
        rc = psmGetBatteryAgePercentage(&d.saludSistema);
        d.salud_l = resRango(rc, d.saludSistema > 0 && d.saludSistema <= 150);
    }
    d.carg_l = res(sv.psm);
    if (R_SUCCEEDED(sv.psm)) {
        // No se usa psmGetBatteryChargeInfoFields: su lista de campos cambia segun el firmware y daba
        // datos falsos (cargador puesto sin estarlo, "0 V, 5.0 A"). Esta otra llamada si es clara
        d.cargador = PsmChargerType_Unconnected;
        d.carg_l = res(psmGetChargerType(&d.cargador));
    }
    leerChip(sv, d);
    // La salud sale de los mAh del chip, como en Hekate. Si no se pueden leer (o no tienen sentido), la del sistema
    d.saludChip = d.chip_l.ok;
    d.saludExacta = d.saludChip ? 100.0 * d.mahLleno / d.mahFabrica : d.saludSistema;
    d.salud = std::round(d.saludExacta);
    if (d.saludChip) d.salud_l = d.chip_l;
    d.soc_l = d.placa_l = res(sv.ts);
    if (R_SUCCEEDED(sv.ts)) {
        d.soc_l = leerTemp(TsLocation_External, TsDeviceCode_LocationExternal, &d.soc);
        d.placa_l = leerTemp(TsLocation_Internal, TsDeviceCode_LocationInternal, &d.placa);
        d.soc = std::round(d.soc);
        d.placa = std::round(d.placa);
    }
}
// El espacio cambia muy poco y consultarlo puede tardar: se lee cada 10 segundos
static void leerDiscos(const Servicios &sv, Datos &d) {
    d.sd = leerDisco(NcmStorageId_SdCard, sv.ns);
    d.interna = leerDisco(NcmStorageId_BuiltInUser, sv.ns);
}
static bool igual(const Lectura &a, const Lectura &b) { return a.ok == b.ok && a.rc == b.rc; }
static bool igual(const Disco &a, const Disco &b) { return igual(a.l, b.l) && a.libre == b.libre && a.total == b.total; }
static bool igual(const Datos &a, const Datos &b) {
    return igual(a.carga_l, b.carga_l) && igual(a.salud_l, b.salud_l) && igual(a.soc_l, b.soc_l)
        && igual(a.placa_l, b.placa_l) && a.carga == b.carga && a.salud == b.salud && a.soc == b.soc
        && a.placa == b.placa && igual(a.sd, b.sd) && igual(a.interna, b.interna);
}

// Modelo, firmware y Atmosphere: no cambian, se leen una vez.
// Si algo falla, en la cabecera sale "?" y el codigo se guarda para el apartado Fallos.
static Result rcModelo = 0, rcFw = 0, rcAms = 0;
static bool esLite = false, esOled = false;  // solo cambia el dibujo de la consola
static void leerSistema() {
    char fw[40] = "?", ams[40] = "?";
    rcModelo = rcFw = setsysInitialize();
    if (R_SUCCEEDED(rcFw)) {
        SetSysProductModel m;
        rcModelo = setsysGetProductModel(&m);
        if (R_SUCCEEDED(rcModelo)) {
            const char *n = m == SetSysProductModel_Nx ? "Switch V1" : m == SetSysProductModel_Iowa ? "Switch V2"
                : m == SetSysProductModel_Hoag ? "Switch Lite" : m == SetSysProductModel_Aula ? "Switch OLED" : "Switch";
            snprintf(modeloTxt, sizeof modeloTxt, "%s", n);
            esLite = m == SetSysProductModel_Hoag;
            esOled = m == SetSysProductModel_Aula;
        }
        SetSysFirmwareVersion v;
        rcFw = setsysGetFirmwareVersion(&v);
        if (R_SUCCEEDED(rcFw)) snprintf(fw, sizeof fw, "%s", v.display_version);
        setsysExit();
    }

    rcAms = splInitialize();
    if (R_SUCCEEDED(rcAms)) {
        u64 v = 0;
        rcAms = splGetConfig((SplConfigItem)65000, &v);  // version de Atmosphere
        if (R_SUCCEEDED(rcAms))
            snprintf(ams, sizeof ams, "%u.%u.%u",
                unsigned(v >> 56) & 0xFF, unsigned(v >> 48) & 0xFF, unsigned(v >> 40) & 0xFF);
        splExit();
    }
    snprintf(versiones, sizeof versiones, "FW %s  ·  AMS %s", fw, ams);
}

// ---------- Idioma y unidades ----------
// Los textos estan en español en el codigo. En ingles, texto() y fmt() los buscan en esta tabla;
// si uno no esta (un numero, una marca), sale tal cual.
static bool ingles = false, fahrenheit = false;
static const char *TEXTOS[][2] = {
    {"valor imposible",
     "impossible value"},
    {"Código %s",
     "Code %s"},
    {"Dio un %s",
     "Gave an %s"},
    {"Sin lectura",
     "No reading"},
    {"Sin datos",
     "No data"},
    {"El sistema no dio el tamaño",
     "The system gave no size"},
    {"%.1f GB libres",
     "%.1f GB free"},
    {"de %.1f GB",
     "of %.1f GB"},
    {"Inicio",
     "Home"},
    {"Prueba de drift",
     "Drift test"},
    {"Test de microSD",
     "microSD test"},
    {"Historial",
     "History"},
    {"Informe",
     "Report"},
    {"Ajustes",
     "Settings"},
    {"Fallos",
     "Errors"},
    {"Acerca de",
     "About"},
    {"Salir",
     "Exit"},
    {"Acerca de ToolNx",
     "About ToolNx"},
    {"Qué hace",
     "What it does"},
    {"Muestra de un vistazo el estado de tu Switch: batería, temperaturas,",
     "Shows the state of your Switch at a glance: battery, temperatures,"},
    {"memorias y sticks. En la microSD guarda su historial, sus ajustes y los",
     "storage and sticks. On the microSD it saves its history, its settings and"},
    {"informes que pidas. Por USB solo hace de puente: decides tú qué se cambia.",
     "the reports you ask for. Over USB it is only a bridge: you decide what changes."},
    {"Intención",
     "Purpose"},
    {"Que cualquiera pueda saber cómo está su consola de forma",
     "To let anyone know how their console is doing in a"},
    {"sencilla y visual, sin tener que ser un experto.",
     "simple, visual way, without being an expert."},
    {"ToolNx es completamente GRATUITA",
     "ToolNx is completely FREE"},
    {"Si la has comprado, es una estafa: reclama tu dinero.",
     "If you paid for it, you were scammed: ask for a refund."},
    {"Agradecimientos",
     "Thanks"},
    {"A Sandra, por su colaboración como tester  ·  TikTok: @sandrazombie24",
     "To Sandra, for her help as a tester  ·  TikTok: @sandrazombie24"},
    {"Hecha por y para la comunidad.",
     "Made by and for the community."},
    {"%s  ·  by kraon  ·  B: volver",
     "%s  ·  by kraon  ·  B: back"},
    {"%s  ·  B: volver",
     "%s  ·  B: back"},
    {"Temperatura del SoC",
     "SoC temperature"},
    {"Temperatura de la placa",
     "Board temperature"},
    {"Salud de la batería",
     "Battery health"},
    {"Carga de la batería",
     "Battery charge"},
    {"Memoria interna",
     "Internal storage"},
    {"Versión de firmware",
     "Firmware version"},
    {"Modelo de consola",
     "Console model"},
    {"Versión de Atmosphère",
     "Atmosphère version"},
    {"La consola dio un valor imposible y ToolNx no lo enseña.",
     "The console gave an impossible value, so ToolNx does not show it."},
    {"Vuelve a abrir ToolNx. Si se repite, avísanos y di qué modelo tienes.",
     "Reopen ToolNx. If it happens again, tell us and say which model you have."},
    {"El sistema no dejó a ToolNx usar este servicio (falta de permiso).",
     "The system did not let ToolNx use this service (no permission)."},
    {"Abre ToolNx desde un juego manteniendo R, no desde el Álbum.",
     "Open ToolNx by holding R while starting a game, not from the Album."},
    {"Este servicio no existe en tu versión de firmware.",
     "This service does not exist in your firmware version."},
    {"Actualiza Atmosphère y ToolNx. Si sigue igual, repórtalo con el código.",
     "Update Atmosphère and ToolNx. If nothing changes, report it with the code."},
    {"Esta lectura no está disponible en tu versión de firmware.",
     "This reading is not available in your firmware version."},
    {"Es normal en firmwares antiguos. El resto de datos sigue siendo válido.",
     "This is normal on old firmware. The rest of the data is still valid."},
    {"El sensor de temperatura no respondió.",
     "The temperature sensor did not respond."},
    {"Vuelve a abrir ToolNx. Si sigue igual, repórtalo con el código.",
     "Reopen ToolNx. If nothing changes, report it with the code."},
    {"El servicio de batería del sistema no respondió.",
     "The system's battery service did not respond."},
    {"No se pudo consultar el espacio de la memoria interna.",
     "Could not check the internal storage space."},
    {"Mira el espacio en Configuración > Gestión de datos.",
     "Check the space in System Settings > Data Management."},
    {"No se pudo consultar el espacio de la microSD.",
     "Could not check the microSD space."},
    {"Comprueba que está bien insertada y que la consola la reconoce.",
     "Check that it is inserted properly and that the console detects it."},
    {"No se pudieron leer los ajustes del sistema.",
     "Could not read the system settings."},
    {"No se detectó la versión de Atmosphère.",
     "The Atmosphère version was not detected."},
    {"ToolNx está pensado para Atmosphère: con otro CFW este dato no sale.",
     "ToolNx is made for Atmosphère: other CFWs do not give this value."},
    {"Fallos de lectura",
     "Reading errors"},
    {"No hay fallos: todas las lecturas han funcionado.",
     "No errors: every reading worked."},
    {"Lecturas que no han funcionado, su motivo probable y qué hacer.",
     "Readings that did not work, the likely reason and what to do."},
    {"%s  ·  código %s",
     "%s  ·  code %s"},
    {"%s  ·  sin datos de tamaño",
     "%s  ·  no size data"},
    {"Qué hacer: %s",
     "What to do: %s"},
    {"derecha",
     "right"},
    {"izquierda",
     "left"},
    {"arriba",
     "up"},
    {"abajo",
     "down"},
    {"Desvío muy alto: ¿tenías un dedo en el stick? Suéltalos y repite.",
     "Very high offset: was a finger on the stick? Let go and repeat."},
    {"Hay drift. Calibra los sticks; si sigue igual, toca limpiarlos o cambiarlos.",
     "Drift found. Calibrate the sticks; if it stays, clean or replace them."},
    {"Hay un desvío pequeño. Calibra los sticks en Configuración y repite.",
     "Small offset found. Calibrate the sticks in System Settings and repeat."},
    {"Sin drift, pero no llega bien a todo el borde. Prueba a calibrar.",
     "No drift, but it does not reach the whole edge. Try calibrating."},
    {"Sin drift en lo que se ha medido, pero has saltado algún paso.",
     "No drift in what was measured, but you skipped a step."},
    {"No se ha detectado drift.",
     "No drift detected."},
    {"Sueltos",
     "At rest"},
    {"Vueltas",
     "Circles"},
    {"Soltar",
     "Release"},
    {"No conectado",
     "Not connected"},
    {"sin medir",
     "not measured"},
    {"Stick izquierdo",
     "Left stick"},
    {"Stick derecho",
     "Right stick"},
    {"bien",
     "good"},
    {"regular",
     "fair"},
    {"mal",
     "bad"},
    {"Suelto",
     "At rest"},
    {"Al soltarlo",
     "After release"},
    {"Temblor",
     "Jitter"},
    {"Llega al borde",
     "Reaches the edge"},
    {"Valores orientativos, no son cifras oficiales de Nintendo.",
     "Guideline values, not official Nintendo figures."},
    {"Mide si los sticks se mueven solos o no vuelven bien al centro.",
     "Checks if the sticks move on their own or do not return to the center."},
    {"Conecta un mando con sticks para empezar.",
     "Connect a controller with sticks to start."},
    {"Lee lo mismo que reciben los juegos. No cambia la calibración.",
     "It reads what games receive. It does not change the calibration."},
    {"Suelta los dos sticks.",
     "Let go of both sticks."},
    {"La medición empieza enseguida.",
     "The measurement is about to start."},
    {"No toques los sticks.",
     "Do not touch the sticks."},
    {"Midiendo si se mueven solos...",
     "Checking if they move on their own..."},
    {"Da dos vueltas completas con cada stick, pegado al borde.",
     "Make two full circles with each stick, along the edge."},
    {"El anillo se va coloreando por donde pasas.",
     "The ring is colored where you have been."},
    {"Empuja cada stick a un lado y suéltalo de golpe.",
     "Push each stick to one side and let it snap back."},
    {"Repite hacia las flechas que parpadean, hasta que no quede ninguna.",
     "Repeat towards the blinking arrows until none are left."},
    {"hecho",
     "done"},
    {"falta %d",
     "%d left"},
    {"faltan %d",
     "%d left"},
    {"suéltalo",
     "let go"},
    {"midiendo...",
     "measuring..."},
    {"Centro",
     "Center"},
    {"B: volver",
     "B: back"},
    {"A: empezar     B: volver",
     "A: start     B: back"},
    {"A: repetir     B: volver",
     "A: repeat     B: back"},
    {"A: saltar este paso     B: volver",
     "A: skip this step     B: back"},
    {"30 días",
     "30 days"},
    {"1 año",
     "1 year"},
    {"Todo",
     "All"},
    {"Historial de batería",
     "Battery history"},
    {"Último registro",
     "Last record"},
    {"Aún no hay ninguno",
     "None yet"},
    {"%s puntos",
     "%s points"},
    {"desde el %s",
     "since %s"},
    {"Cambio",
     "Change"},
    {"Hacen falta dos días",
     "Two days needed"},
    {"%d día",
     "%d day"},
    {"%d días",
     "%d days"},
    {"Registrados",
     "Recorded"},
    {"en este periodo",
     "in this period"},
    {"Se apunta una vez al día, al abrir ToolNx. Se guarda en la microSD.",
     "Recorded once a day, when you open ToolNx. Saved on the microSD."},
    {"Pon la fecha de la consola para poder guardar el historial.",
     "Set the console's date so the history can be saved."},
    {"Hoy no se ha podido leer el chip de la batería.",
     "The battery chip could not be read today."},
    {"No se ha podido guardar en la microSD. Mira si está llena o protegida.",
     "Could not save to the microSD. Check if it is full or locked."},
    {"Vuelve a abrir ToolNx otro día y empezarás a ver la evolución.",
     "Open ToolNx again another day to start seeing the changes."},
    {"Izquierda / derecha: periodo     B: volver",
     "Left / right: period     B: back"},
    {"El motivo del fallo y qué hacer están en Menú > Fallos.",
     "The reason for the error and what to do are in Menu > Errors."},
    {"Bien, regular y mal son valores orientativos, no cifras oficiales de Nintendo.",
     "Good, fair and bad are guideline values, not official Nintendo figures."},
    {"A / B: cerrar",
     "A / B: close"},
    {"Temperatura",
     "Temperature"},
    {"Últimos 5 minutos",
     "Last 5 minutes"},
    {"Placa",
     "Board"},
    {"hace 5 min",
     "5 min ago"},
    {"ahora",
     "now"},
    {"sensor de la placa",
     "board sensor"},
    {"Máxima",
     "Highest"},
    {"desde que abriste",
     "since you opened it"},
    {"Mínima",
     "Lowest"},
    {"Parado",
     "Stopped"},
    {"Ventilador",
     "Fan"},
    {"nivel, no rpm",
     "level, not rpm"},
    {"El SoC es el chip principal: procesador y gráfica. Es normal que se caliente al jugar.",
     "The SoC is the main chip: processor and graphics. It is normal for it to heat up in games."},
    {"Bien: menos de 60 °C     Regular: de 60 a 74 °C     Mal: 75 °C o más",
     "Good: below 60 °C     Fair: 60 to 74 °C     Bad: 75 °C or more"},
    {"Bien: menos de 140 °F     Regular: de 140 a 165 °F     Mal: 167 °F o más",
     "Good: below 140 °F     Fair: 140 to 165 °F     Bad: 167 °F or more"},
    {"Si pasa de 75 °C a menudo, revisa el ventilador y la pasta térmica.",
     "If it often goes over 75 °C, check the fan and the thermal paste."},
    {"Si pasa de 167 °F a menudo, revisa el ventilador y la pasta térmica.",
     "If it often goes over 167 °F, check the fan and the thermal paste."},
    {"No lo da",
     "Not given"},
    {"Superado",
     "Exceeded"},
    {"%d a %d %%",
     "%d to %d %%"},
    {"ocupado",
     "used"},
    {"Espacio libre",
     "Free space"},
    {"%.0f %% del total",
     "%.0f %% of total"},
    {"Ocupado: %.1f GB",
     "Used: %.1f GB"},
    {"Es la memoria de la emuMMC, no la de la consola.",
     "This is the emuMMC storage, not the console's."},
    {"Según el sistema de la consola.",
     "According to the console's system."},
    {"Sin iniciar",
     "Not started"},
    {"tope 12.5 MB/s",
     "max 12.5 MB/s"},
    {"tope 25 MB/s",
     "max 25 MB/s"},
    {"tope 50 MB/s",
     "max 50 MB/s"},
    {"tope 104 MB/s",
     "max 104 MB/s"},
    {"Modo de conexión",
     "Bus mode"},
    {"Desconocido",
     "Unknown"},
    {"Tarjeta entera",
     "Whole card"},
    {"tamaño real",
     "real size"},
    {"Otras partes",
     "Other parts"},
    {"fuera de este total",
     "not in this total"},
    {"Desgaste",
     "Wear"},
    {"No se sabe",
     "Unknown"},
    {"no hay dato",
     "no data"},
    {"Aquí se guardan juegos, capturas y homebrew. Se mide el espacio, no el desgaste.",
     "Games, screenshots and homebrew are stored here. Space is measured, not wear."},
    {"Libre:  Bien: 15 % o más     Regular: menos del 15 %     Mal: menos del 5 %",
     "Free:  Good: 15 % or more     Fair: below 15 %     Bad: below 5 %"},
    {"Para saber si tiene errores, usa Menú > Banco de pruebas > microSD.",
     "To check it for errors, use Menu > Test bench > microSD."},
    {"memoria real",
     "real storage"},
    {"de su vida útil",
     "of its lifespan"},
    {"Desgaste A",
     "Wear A"},
    {"Desgaste B",
     "Wear B"},
    {"Aviso",
     "Warning"},
    {"Urgente",
     "Urgent"},
    {"Reserva",
     "Spares"},
    {"bloques de repuesto",
     "spare blocks"},
    {"Sistema",
     "System"},
    {"en la microSD",
     "on the microSD"},
    {"Guarda el sistema, partidas y juegos. El desgaste lo apunta la propia memoria, de 10 en 10 %.",
     "Holds the system, saves and games. The storage records its own wear, in steps of 10 %."},
    {"Con poco espacio pueden fallar descargas y actualizaciones.",
     "With little space, downloads and updates can fail."},
    {"Batería",
     "Battery"},
    {"Carga",
     "Charge"},
    {"cargando",
     "charging"},
    {"enchufada",
     "plugged in"},
    {"sin cargador",
     "no charger"},
    {"Según el chip: %.0f mAh, %.1f %%",
     "From the chip: %.0f mAh, %.1f %%"},
    {"Sin lectura del chip",
     "No chip reading"},
    {"Salud",
     "Health"},
    {"Llena: %.0f de %.0f mAh",
     "Full: %.0f of %.0f mAh"},
    {"Exacta: %s %%",
     "Exact: %s %%"},
    {"Según el sistema: sin lectura del chip",
     "From the system: no chip reading"},
    {"Capacidad: sin lectura del chip",
     "Capacity: no chip reading"},
    {"de la batería",
     "of the battery"},
    {"Voltaje",
     "Voltage"},
    {"entran",
     "in:"},
    {"salen",
     "out:"},
    {"Corriente",
     "Current"},
    {"actualizando...",
     "updating..."},
    {"casi nada",
     "almost none"},
    {"Cargador",
     "Charger"},
    {"Conectado",
     "Connected"},
    {"sin enchufar",
     "not plugged in"},
    {"potencia completa",
     "full power"},
    {"poca potencia",
     "low power"},
    {"no compatible del todo",
     "not fully supported"},
    {"La salud es la capacidad que conserva comparada con cuando era nueva.",
     "Health is the capacity it keeps compared to when it was new."},
    {"Bien: 80 % o más     Regular: de 60 a 79 %     Mal: menos del 60 %",
     "Good: 80 % or more     Fair: 60 to 79 %     Bad: below 60 %"},
    {"Por debajo del 60 % durará bastante menos: plantéate cambiarla.",
     "Below 60 % it will last much less: consider replacing it."},
    {"Escribir",
     "Write"},
    {"Comparar",
     "Compare"},
    {"Pequeñas",
     "Small"},
    {"sin empezar",
     "not started"},
    {"en marcha",
     "running"},
    {"terminado",
     "finished"},
    {"cancelado",
     "cancelled"},
    {"parado",
     "stopped"},
    {"Velocidad, MB/s",
     "Speed, MB/s"},
    {"Escritura",
     "Write"},
    {"Lectura",
     "Read"},
    {"Archivo de prueba: %d MB",
     "Test file: %d MB"},
    {"media",
     "average"},
    {"%.0f por s",
     "%.0f per s"},
    {"%.2f ms cada una",
     "%.2f ms each"},
    {"de 4 KB, salteadas",
     "4 KB, scattered"},
    {"Lecturas pequeñas",
     "Small reads"},
    {"Bytes distintos",
     "Wrong bytes"},
    {"comparado entero",
     "fully compared"},
    {"de momento",
     "so far"},
    {"Escribe un archivo temporal, lo lee, compara cada byte y lo borra.",
     "Writes a temporary file, reads it, compares every byte and deletes it."},
    {"No toca tus archivos. Comprueba solo esa parte de la tarjeta, no toda.",
     "It does not touch your files. It checks only that part of the card, not all of it."},
    {"Escribiendo...",
     "Writing..."},
    {"Leyendo y comparando...",
     "Reading and comparing..."},
    {"Haciendo lecturas pequeñas...",
     "Doing small reads..."},
    {"No saques la microSD ni apagues la consola.",
     "Do not remove the microSD or turn off the console."},
    {"Has cancelado el test. El archivo temporal ya está borrado.",
     "You cancelled the test. The temporary file is already deleted."},
    {"Ojo: antes de cancelar ya había datos distintos.",
     "Careful: there were already wrong bytes before you cancelled."},
    {"Sin terminar no se puede decir cómo está la tarjeta.",
     "An unfinished test cannot tell how the card is."},
    {"No hay espacio suficiente en la microSD.",
     "There is not enough space on the microSD."},
    {"Hace falta el tamaño del test y 1 GB más. Prueba con uno más pequeño.",
     "You need the test size plus 1 GB. Try a smaller one."},
    {"Queda poca batería para hacer el test.",
     "The battery is too low for the test."},
    {"Carga la consola por encima del 15 % o conéctala al cargador.",
     "Charge the console above 15 % or plug in the charger."},
    {"No hay memoria libre para el test.",
     "There is no free memory for the test."},
    {"La microSD dio un error y el test se paró. Código %s.",
     "The microSD gave an error and the test stopped. Code %s."},
    {"Haz una copia de tus datos y repite. Si se repite, revisa la tarjeta en un PC.",
     "Back up your data and repeat. If it happens again, check the card on a PC."},
    {"La tarjeta devolvió datos distintos a los que se escribieron.",
     "The card returned data that is not what was written."},
    {"Haz una copia de tus datos cuanto antes y no te fíes de esta tarjeta.",
     "Back up your data as soon as possible and do not trust this card."},
    {"Sin errores en los %d MB comprobados.",
     "No errors in the %d MB checked."},
    {"No comprueba el resto de la tarjeta ni detecta todas las tarjetas falsas.",
     "It does not check the rest of the card or detect every fake card."},
    {"La velocidad es la de ahora mismo: en emuMMC el sistema usa la misma tarjeta.",
     "This is the speed right now: on emuMMC the system uses the same card."},
    {"Izquierda / derecha: tamaño     A: empezar     B: volver",
     "Left / right: size     A: start     B: back"},
    {"B: cancelar",
     "B: cancel"},
    {"A: otra vez     B: volver",
     "A: again     B: back"},
    {"para comparar con otras consolas",
     "to compare with other consoles"},
    {"%d fallo",
     "%d error"},
    {"%d fallos",
     "%d errors"},
    {"Qué lleva",
     "What is included"},
    {"Modelo, firmware y Atmosphère",
     "Model, firmware and Atmosphère"},
    {"Temperatura y ventilador",
     "Temperature and fan"},
    {"Memoria interna y microSD",
     "Internal storage and microSD"},
    {"hecha",
     "done"},
    {"sin hacer",
     "not done"},
    {"Lecturas que fallan",
     "Failed readings"},
    {"ninguna",
     "none"},
    {"Qué no lleva",
     "What is not included"},
    {"Números de serie",
     "Serial numbers"},
    {"Tu cuenta ni tu nombre",
     "Your account or your name"},
    {"Tus juegos o partidas",
     "Your games or saves"},
    {"Datos de tu red",
     "Your network data"},
    {"ToolNx no lo envía a nadie: es un archivo",
     "ToolNx does not send it to anyone: it is a"},
    {"de texto en tu microSD. Puedes leerlo",
     "text file on your microSD, in Spanish. You"},
    {"antes de compartirlo.",
     "can read it before sharing it."},
    {"Informe guardado en la microSD:",
     "Report saved on the microSD:"},
    {"No se ha podido guardar el informe.",
     "The report could not be saved."},
    {"Para que sea más útil, pasa antes por el Banco de pruebas.",
     "To make it more useful, go through the Test bench first."},
    {"Mira si la microSD está llena o protegida.",
     "Check if the microSD is full or locked."},
    {"Hazlos sin cerrar ToolNx, para que entren en el informe.",
     "Do them without closing ToolNx, so they are included in the report."},
    {"Puedes pasarlo al PC o al móvil y enviarlo a quien te lo haya pedido.",
     "You can copy it to your PC or phone and send it to whoever asked for it."},
    {"Se guarda en la carpeta /switch/ToolNx.",
     "It is saved in the /switch/ToolNx folder."},
    {"A: guardar otro     B: volver",
     "A: save another     B: back"},
    {"A: guardar informe     B: volver",
     "A: save report     B: back"},
    {"ninguno",
     "none"},
    {"A: elegir     B: cerrar",
     "A: select     B: close"},
    {"Placa: %s",
     "Board: %s"},
    {"Placa: sin lectura",
     "Board: no reading"},
    {"Carga actual: %u %%",
     "Charge now: %u %%"},
    {"Carga: sin lectura",
     "Charge: no reading"},
    {"Salud según el sistema",
     "Health from the system"},
    {"Cruceta: elegir   A: info",
     "D-pad: select   A: info"},
    {"-: menú   +: salir",
     "-: menu   +: exit"},
    {"\n\n  ToolNx no ha podido %s.\n\n  Pulsa + para salir.\n",
     "\n\n  ToolNx could not %s.\n\n  Press + to exit.\n"},
    {"cargar la letra del sistema",
     "load the system font"},
    {"iniciar la pantalla",
     "start the display"},
    {"Idioma",
     "Language"},
    {"Solo cambia los textos de ToolNx.",
     "Only changes the text in ToolNx."},
    {"En qué unidad se ven el SoC, la placa y la batería.",
     "The unit used for the SoC, the board and the battery."},
    {"Se guardan en la microSD y solo afectan a ToolNx.",
     "They are saved on the microSD and only affect ToolNx."},
    {"No cambian la configuración de la consola.",
     "They do not change the console's settings."},
    {"No se han podido guardar los ajustes en la microSD.",
     "The settings could not be saved on the microSD."},
    {"Valen hasta que cierres ToolNx.",
     "They will last until you close ToolNx."},
    {"Cruceta: elegir     A: cambiar     B: volver",
     "D-pad: select     A: change     B: back"},
    {"Banco de pruebas",
     "Test bench"},
    {"Botones",
     "Buttons"},
    {"Stick",
     "Stick"},
    {"Arriba",
     "Up"},
    {"Derecha",
     "Right"},
    {"Abajo",
     "Down"},
    {"Izquierda",
     "Left"},
    {"Funcionan todos",
     "They all work"},
    {"botones pulsados",
     "buttons pressed"},
    {"Último nuevo: %s",
     "Last new one: %s"},
    {"Pulsa también los dos sticks hacia dentro.",
     "Also press both sticks in."},
    {"SL y SR: solo con los Joy-Con sueltos.",
     "SL and SR: only with detached Joy-Con."},
    {"Conecta un mando para empezar.",
     "Connect a controller to start."},
    {"HOME y Captura los usa la consola y no se pueden probar aquí.",
     "HOME and Capture belong to the console and cannot be tested here."},
    {"Mantén B para volver",
     "Hold B to go back"},
    {"Pantalla táctil",
     "Touch screen"},
    {"Solo funciona en modo portátil.",
     "It only works in handheld mode."},
    {"Saca la consola del dock para probarla.",
     "Take the console out of the dock to test it."},
    {"Responde toda la pantalla",
     "The whole screen responds"},
    {"Las casillas oscuras aún no han respondido",
     "The dark squares have not responded yet"},
    {"Pasa el dedo por toda la pantalla",
     "Slide your finger over the whole screen"},
    {"Dedos a la vez: %d",
     "Fingers at once: %d"},
    {"A: borrar     B: volver",
     "A: clear     B: back"},
    {"Píxeles",
     "Pixels"},
    {"Busca puntos que no cambien de color o se queden apagados.",
     "Look for dots that do not change color or stay dark."},
    {"Ahora mismo estás probando la tele, no la consola.",
     "Right now you are testing the TV, not the console."},
    {"Este aviso se quita solo en unos segundos.",
     "This message goes away in a few seconds."},
    {"A o tocar: siguiente color     B: volver",
     "A or tap: next color     B: back"},
    {"Vibración",
     "Vibration"},
    {"Mando derecho",
     "Right side"},
    {"Mando izquierdo",
     "Left side"},
    {"Mantén R o ZR",
     "Hold R or ZR"},
    {"Mantén L o ZL",
     "Hold L or ZL"},
    {"Suave",
     "Soft"},
    {"Media",
     "Medium"},
    {"Fuerte",
     "Strong"},
    {"Fuerza",
     "Strength"},
    {"Mantén pulsado y nota si vibra igual en los dos lados.",
     "Hold it and feel if both sides vibrate the same."},
    {"ToolNx no puede medirlo: eso lo decides tú.",
     "ToolNx cannot measure this: you decide."},
    {"La Switch Lite no tiene vibración.",
     "The Switch Lite has no vibration."},
    {"Se puede probar con unos Joy-Con o un mando Pro conectados.",
     "You can test it with Joy-Con or a Pro Controller connected."},
    {"La consola no dejó usar la vibración de este mando.",
     "The console did not allow vibration on this controller."},
    {"La vibración está desactivada en la consola.",
     "Vibration is turned off on the console."},
    {"Actívala en Configuración > Mandos y sensores.",
     "Turn it on in System Settings > Controllers and Sensors."},
    {"Con un solo Joy-Con vibra el mismo con cualquiera de los botones.",
     "With a single Joy-Con, any of the buttons makes it vibrate."},
    {"X: los dos a la vez     Izquierda / derecha: fuerza     B: volver",
     "X: both at once     Left / right: strength     B: back"},
    {"Altavoces",
     "Speakers"},
    {"Altavoz derecho",
     "Right speaker"},
    {"Altavoz izquierdo",
     "Left speaker"},
    {"R: probar",
     "R: test"},
    {"L: probar",
     "L: test"},
    {"Escucha si suena solo el lado que se ilumina, claro y sin zumbidos.",
     "Listen: only the lit side should sound, clear and without buzzing."},
    {"ToolNx no puede oírlo: eso lo decides tú. Sube el volumen poco a poco.",
     "ToolNx cannot hear it: you decide. Turn the volume up slowly."},
    {"La consola no dejó usar el sonido.",
     "The console did not allow sound."},
    {"Con auriculares o en la tele, el sonido sale por ahí.",
     "With headphones or on the TV, the sound comes out there."},
    {"A: los dos     X: de grave a agudo     B: volver",
     "A: both     X: low to high     B: back"},
    {"Sticks",
     "Sticks"},
    {"Táctil",
     "Touch"},
    {"drift y recorrido",
     "drift and range"},
    {"que respondan",
     "that they respond"},
    {"toda la pantalla",
     "the whole screen"},
    {"puntos muertos",
     "dead dots"},
    {"de cada mando",
     "of each side"},
    {"cada lado",
     "each side"},
    {"errores y velocidad",
     "errors and speed"},
    {"Elige qué quieres probar",
     "Choose what to test"},
    {"Lo que haya marcado como hecho entra en el informe hasta que cierres ToolNx.",
     "Anything marked as done is included in the report until you close ToolNx."},
    {"Cruceta: elegir     A: empezar     B: volver",
     "D-pad: select     A: start     B: back"},
    {"Pruebas de botones y pantalla",
     "Button and screen tests"},
    {"hechas",
     "done"},
    {"Conectar al PC",
     "Connect to PC"},
    {"Sin conectar",
     "Not connected yet"},
    {"Copiando al PC",
     "Copying to the PC"},
    {"Copiando a la consola",
     "Copying to the console"},
    {"Conectada",
     "Connected"},
    {"Esperando al PC...",
     "Waiting for the PC..."},
    {"Desde el PC se puede",
     "From the PC you can"},
    {"Se elige antes de conectar.",
     "Choose it before connecting."},
    {"Solo ver y copiar",
     "Only view and copy"},
    {"Ver, copiar y cambiar",
     "View, copy and change"},
    {"Copiados al PC: %u     Recibidos: %u     Borrados: %u",
     "Copied to PC: %u     Received: %u     Deleted: %u"},
    {"Renombrados: %u     Rechazados: %u     Copias cortadas: %u",
     "Renamed: %u     Refused: %u     Unfinished copies: %u"},
    {"No se ha podido conectar por USB. Cierra ToolNx y vuelve a abrirlo.",
     "Could not connect over USB. Close ToolNx and open it again."},
    {"Lo que borres o cambies desde el PC se borra o cambia de verdad.",
     "Anything you delete or change from the PC is really deleted or changed."},
    {"No se puede deshacer. ToolNx solo hace de puente: no borra nada por su cuenta.",
     "It cannot be undone. ToolNx is only a bridge: it deletes nothing on its own."},
    {"ToolNx solo hace de puente: no borra ni cambia nada.",
     "ToolNx is only a bridge: it does not delete or change anything."},
    {"En este modo tampoco se puede borrar ni cambiar nada desde el PC.",
     "In this mode nothing can be deleted or changed from the PC either."},
    {"Las carpetas Nintendo y emuMMC se pueden copiar al PC, pero nunca cambiar.",
     "The Nintendo and emuMMC folders can be copied to the PC, but never changed."},
    {"No quites el cable ni la microSD hasta que termine.",
     "Do not remove the cable or the microSD until it finishes."},
    {"Pulsa A antes de quitar el cable.",
     "Press A before you unplug the cable."},
    {"Conecta la consola al PC con un cable USB de datos.",
     "Connect the console to the PC with a USB data cable."},
    {"Espera a que termine la copia",
     "Wait until the copy finishes"},
    {"A: desconectar",
     "A: disconnect"},
    {"Izquierda / derecha: permisos     A: conectar     B: volver",
     "Left / right: permissions     A: connect     B: back"},
    {"Preguntas",
     "Questions"},
    {"Preguntas frecuentes",
     "Common questions"},
    {"Arriba / abajo: elegir     B: volver",
     "Up / down: select     B: back"},
    {"¿Puede dañar mi Switch?",
     "Can it harm my Switch?"},
    {"¿Me pueden banear por usarla?",
     "Can I get banned for using it?"},
    {"¿Envía mis datos a alguien?",
     "Does it send my data to anyone?"},
    {"¿Es seguro conectarla al PC?",
     "Is it safe to connect it to the PC?"},
    {"¿Por qué no puedo cambiar las carpetas Nintendo y emuMMC?",
     "Why can't I change the Nintendo and emuMMC folders?"},
    {"El PC no ve la consola. ¿Qué hago?",
     "The PC does not see the console. What do I do?"},
    {"¿Son fiables los datos?",
     "Can I trust the data?"},
    {"¿El test de microSD borra mis archivos?",
     "Does the microSD test delete my files?"},
    {"ToolNx lee datos: no cambia el sistema, la batería ni la velocidad de la consola.",
     "ToolNx reads data: it does not change the system, the battery or the console's speed."},
    {"En la microSD solo guarda su historial, sus ajustes y los informes que pidas.",
     "On the microSD it only saves its history, its settings and the reports you ask for."},
    {"Ningún programa es infalible: ten siempre una copia de tu microSD.",
     "No program is perfect: always keep a backup of your microSD."},
    {"ToolNx no se conecta a internet ni habla con Nintendo.",
     "ToolNx does not go online or talk to Nintendo."},
    {"El riesgo viene de tener la consola con CFW: Nintendo puede banearla por eso.",
     "The risk comes from having CFW on the console: Nintendo can ban it for that."},
    {"Nadie puede prometerte que no pasará, uses ToolNx o no.",
     "Nobody can promise it will not happen, with or without ToolNx."},
    {"No. Todo se queda en tu consola y en tu microSD.",
     "No. Everything stays on your console and your microSD."},
    {"El informe es un archivo de texto: tú decides si lo compartes y puedes leerlo antes.",
     "The report is a text file: you decide whether to share it and can read it first."},
    {"No lleva números de serie, cuentas ni juegos.",
     "It has no serial numbers, accounts or games."},
    {"En «Solo ver y copiar» no se puede borrar ni cambiar nada desde el PC.",
     "In \"Only view and copy\" nothing can be deleted or changed from the PC."},
    {"En «Ver, copiar y cambiar», lo que borres en el PC se borra de verdad.",
     "In \"View, copy and change\", what you delete on the PC is really deleted."},
    {"No quites el cable a media copia: ese archivo quedaría incompleto.",
     "Do not unplug the cable during a copy: that file would be left incomplete."},
    {"La consola las usa mientras está encendida: ahí están los juegos y la emuMMC.",
     "The console uses them while it is on: your games and the emuMMC are there."},
    {"Cambiarlas en ese momento podría estropearlas. Copiarlas al PC sí se puede.",
     "Changing them at that moment could break them. Copying them to the PC is fine."},
    {"Para cambiarlas, apaga la consola y usa un lector de tarjetas.",
     "To change them, turn the console off and use a card reader."},
    {"Mira que el cable sea de datos: algunos solo sirven para cargar.",
     "Check that it is a data cable: some cables only charge."},
    {"Prueba otro puerto USB del PC, sin adaptadores ni dock.",
     "Try another USB port on the PC, without adapters or the dock."},
    {"Desconecta con A y vuelve a conectar. En Mac hace falta un programa para MTP.",
     "Disconnect with A and connect again. On a Mac you need an MTP program."},
    {"Los da la propia consola y sus chips. Si uno no se puede leer, ToolNx lo dice.",
     "They come from the console and its chips. If one cannot be read, ToolNx says so."},
    {"Los mAh los calcula el chip de la batería y es normal que varíen un poco.",
     "The battery chip works out the mAh, so small changes are normal."},
    {"«Bien», «regular» y «mal» son valores orientativos de ToolNx, no de Nintendo.",
     "\"Good\", \"fair\" and \"bad\" are ToolNx guidelines, not Nintendo's."},
    {"No. Escribe un archivo temporal en el espacio libre y lo borra al terminar.",
     "No. It writes a temporary file in the free space and deletes it when it ends."},
    {"Solo comprueba esa parte de la tarjeta, no toda.",
     "It checks only that part of the card, not all of it."},
    {"Repetirlo muchas veces seguidas gasta un poco la tarjeta.",
     "Repeating it many times in a row wears the card a little."},
    {"A: elegir   B: cerrar   Y: orden original",
     "A: select   B: close   Y: original order"},
    {"Arrastra o X + cruceta: mover",
     "Drag or X + D-pad: move"},
    {"Mandos",
     "Controllers"},
    {"Joy-Con izquierdo",
     "Left Joy-Con"},
    {"Joy-Con derecho",
     "Right Joy-Con"},
    {"Mando Pro o compatible",
     "Pro Controller or similar"},
    {"Consola con los controles",
     "Console with its controls"},
    {"Se actualiza solo",
     "Updates by itself"},
    {"Los controles de la Switch Lite son parte de la consola.",
     "The Switch Lite's controls are part of the console."},
    {"No tienen batería propia. Conecta un mando para ver la suya.",
     "They have no battery of their own. Connect a controller to see its battery."},
    {"No hay ningún mando conectado.",
     "No controller is connected."},
    {"Conecta uno y aparecerá aquí.",
     "Connect one and it will show up here."},
    {"Batería: nivel %d de 4",
     "Battery: level %d of 4"},
    {"enchufado, no está cargando",
     "plugged in, not charging"},
    {"sin cargar",
     "not charging"},
    {"unido a la consola",
     "attached to the console"},
    {"conectado por cable",
     "connected by cable"},
    {"sin cable",
     "wireless"},
    {"La consola solo da 5 niveles de batería, del 0 al 4. No hay un porcentaje.",
     "The console only gives 5 battery levels, from 0 to 4. There is no percentage."},
    {"Tampoco dice cómo está de gastada la batería del mando.",
     "It does not say how worn the controller's battery is either."},
    {"Salen los mandos unidos a la consola y el del jugador 1.",
     "It shows the controllers attached to the console and player 1's."},
    {"Giroscopio",
     "Gyroscope"},
    {"Giro",
     "Motion"},
    {"movimiento",
     "motion sensor"},
    {"Sin datos del sensor",
     "No sensor data"},
    {"Quieto: %.1f °/s",
     "Still: %.1f °/s"},
    {"Quieto: midiendo...",
     "Still: measuring..."},
    {"Adelante y atrás",
     "Forwards and back"},
    {"A los lados",
     "Side to side"},
    {"Sobre la mesa",
     "Flat on the table"},
    {"La consola no dejó usar el giroscopio de este mando.",
     "The console did not allow this controller's gyroscope."},
    {"Este mando no da datos de movimiento.",
     "This controller gives no motion data."},
    {"Algunos mandos de otras marcas no llevan giroscopio.",
     "Some third-party controllers have no gyroscope."},
    {"Sigue notando movimiento. ¿Está sobre una mesa firme?",
     "It still senses movement. Is it on a steady table?"},
    {"Si está quieto del todo y no avanza, el sensor puede estar fallando.",
     "If it is completely still and nothing happens, the sensor may be faulty."},
    {"Déjalo quieto sobre una mesa, sin tocarlo.",
     "Leave it still on a table, without touching it."},
    {"La medición empieza sola y dura 3 segundos.",
     "The measurement starts by itself and takes 3 seconds."},
    {"Ahora cógelo y gíralo en todas las direcciones.",
     "Now pick it up and turn it in every direction."},
    {"Se encienden las dos marcas de cada giro cuando el sensor lo nota.",
     "Both marks of each turn light up when the sensor feels it."},
    {"El giroscopio responde bien en todas las direcciones.",
     "The gyroscope responds well in every direction."},
    {"Quieto, no se mueve solo.",
     "When still, it does not move on its own."},
    {"Responde a los giros, pero quieto se mueve solo.",
     "It responds to turns, but moves on its own when still."},
    {"Calíbralo en Configuración > Mandos y sensores, sobre una mesa, y repite.",
     "Calibrate it in System Settings > Controllers and Sensors, on a table, and repeat."},
    {"Con los Joy-Con unidos se mide un solo sensor. Suéltalos para medir los dos.",
     "With the Joy-Con attached, only one sensor is measured. Detach them to measure both."},
    {"Bien: menos de 1 °/s     Regular: de 1 a 3     Mal: 3 o más. Son valores orientativos.",
     "Good: below 1 °/s     Fair: 1 to 3     Bad: 3 or more. These are guideline values."},
};
static const char *tr(const char *s) {
    if (!ingles) return s;
    static const int H = 1024;
    static short indice[H];  // 0 vacio; si no, posicion + 1
    static bool lista = false;
    auto hash = [](const char *p) { u32 k = 2166136261u; while (*p) k = (k ^ Uint8(*p++)) * 16777619u; return k % H; };
    if (!lista) {
        lista = true;
        for (size_t i = 0; i < sizeof TEXTOS / sizeof *TEXTOS; i++) {
            u32 k = hash(TEXTOS[i][0]);
            while (indice[k]) k = (k + 1) % H;
            indice[k] = short(i + 1);
        }
    }
    for (u32 k = hash(s); indice[k]; k = (k + 1) % H)
        if (!strcmp(TEXTOS[indice[k] - 1][0], s)) return TEXTOS[indice[k] - 1][1];
    return s;
}
// snprintf que traduce el formato
__attribute__((format(printf, 3, 4))) static void fmt(char *t, size_t n, const char *f, ...) {
    va_list a;
    va_start(a, f);
    vsnprintf(t, n, tr(f), a);
    va_end(a);
}
static float grados(float c) { return fahrenheit ? c * 9 / 5 + 32 : c; }
static void escribirGrados(char *t, size_t n, float c, int decimales) {
    snprintf(t, n, "%.*f °%c", decimales, grados(c), fahrenheit ? 'F' : 'C');
}

// Opciones del menu, en su orden original. ORDEN dice que opcion va en cada sitio y se guarda en los ajustes por su nombre
enum { OP_INICIO, OP_USB, OP_PRUEBAS, OP_MANDOS, OP_INFORME, OP_HISTORIAL, OP_FALLOS, OP_AJUSTES, OP_PREGUNTAS, OP_ACERCA, OP_SALIR, N_OPCIONES };
static const char *OPCIONES[N_OPCIONES] = {"Inicio", "Conectar al PC", "Banco de pruebas", "Mandos", "Informe", "Historial", "Fallos", "Ajustes", "Preguntas", "Acerca de", "Salir"};
static const char *CLAVES[N_OPCIONES] = {"inicio", "pc", "pruebas", "mandos", "informe", "historial", "fallos", "ajustes", "preguntas", "acerca", "salir"};
static int ORDEN[N_OPCIONES] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10};
static bool ordenCambiado = false;  // falta guardarlo
static bool ordenOriginal() {
    for (int i = 0; i < N_OPCIONES; i++) if (ORDEN[i] != i) return false;
    return true;
}
static void moverOpcion(int de, int a) {
    int o = ORDEN[de];
    for (; de < a; de++) ORDEN[de] = ORDEN[de + 1];
    for (; de > a; de--) ORDEN[de] = ORDEN[de - 1];
    ORDEN[a] = o;
    ordenCambiado = true;
}
// Se saltan los nombres desconocidos o repetidos, y lo que falte vuelve a su sitio: nunca se pierde una opcion
static void leerOrden(const char *t) {
    int n = 0;
    bool esta[N_OPCIONES] = {};
    while (*t && *t != '\n' && *t != '\r') {
        size_t l = strcspn(t, ",\r\n");
        for (int i = 0; i < N_OPCIONES; i++)
            if (!esta[i] && strlen(CLAVES[i]) == l && !strncmp(t, CLAVES[i], l)) { esta[i] = true; ORDEN[n++] = i; }
        t += l;
        if (*t == ',') t++;
    }
    for (int i = 0; i < N_OPCIONES; i++) {
        if (esta[i]) continue;
        int donde = SDL_min(i, n);
        for (int j = n++; j > donde; j--) ORDEN[j] = ORDEN[j - 1];
        ORDEN[donde] = i;
    }
}

static const char *RUTA_AJUSTES = "sdmc:/switch/ToolNx/ajustes.txt";
static bool ajustesMal = false;  // no se pudieron guardar
static int filaAjustes = 0;
static void leerAjustes() {
    // La primera vez, lo que use la consola: español si esta en español, y °F si es de region americana y no esta en español
    if (R_SUCCEEDED(setInitialize())) {
        u64 codigoIdioma = 0;
        SetLanguage l = SetLanguage_ENUS;
        SetRegion r = SetRegion_EUR;
        if (R_SUCCEEDED(setGetSystemLanguage(&codigoIdioma)) && R_SUCCEEDED(setMakeLanguage(codigoIdioma, &l)))
            ingles = l != SetLanguage_ES && l != SetLanguage_ES419;
        if (R_SUCCEEDED(setGetRegionCode(&r))) fahrenheit = r == SetRegion_USA && l == SetLanguage_ENUS;
        setExit();
    }
    FILE *f = fopen(RUTA_AJUSTES, "r");
    if (!f) return;
    char linea_[160];
    while (fgets(linea_, sizeof linea_, f)) {
        if (!strncmp(linea_, "idioma=es", 9)) ingles = false;
        if (!strncmp(linea_, "idioma=en", 9)) ingles = true;
        if (!strncmp(linea_, "temperatura=C", 13)) fahrenheit = false;
        if (!strncmp(linea_, "temperatura=F", 13)) fahrenheit = true;
        if (!strncmp(linea_, "menu=", 5)) leerOrden(linea_ + 5);
    }
    fclose(f);
}
static void guardarAjustes() {
    mkdir("sdmc:/switch", 0777);
    mkdir("sdmc:/switch/ToolNx", 0777);
    FILE *f = fopen(RUTA_AJUSTES, "w");
    ajustesMal = !f || fprintf(f, "idioma=%s\ntemperatura=%c\n", ingles ? "en" : "es", fahrenheit ? 'F' : 'C') < 0;
    if (f) for (int i = 0; i < N_OPCIONES; i++)
        if (fprintf(f, "%s%s%s", i ? "," : "menu=", CLAVES[ORDEN[i]], i == N_OPCIONES - 1 ? "\n" : "") < 0) ajustesMal = true;
    if (f && fclose(f) != 0) ajustesMal = true;
    ordenCambiado = false;
}

static SDL_Renderer *ren;
static TTF_Font *grande, *peq, *titulo;
static const SDL_Color BLANCO = {240,240,238,255}, GRIS = {160,160,155,255}, FONDO = {26,26,25,255},
    TARJETA = {38,38,36,255}, BORDE = {68,68,64,255}, VERDE = {95,200,125,255},
    AMBAR = {230,170,60,255}, ROJO = {235,90,90,255}, AZUL = {105,165,240,255};

// Nivel de cada dato: 0 bien, 1 regular, 2 mal, -1 sin dato.
// Son los mismos limites que explica la ventana de informacion.
static int nivelSoc(const Datos &d) { return !d.soc_l.ok ? -1 : d.soc < 60 ? 0 : d.soc < 75 ? 1 : 2; }
static int nivelSalud(const Datos &d) { return !d.salud_l.ok ? -1 : d.salud >= 80 ? 0 : d.salud >= 60 ? 1 : 2; }
// Porcentaje libre redondeado: el mismo numero que sale en pantalla y el que decide el color
static double pctLibre(const Disco &k) { return std::round(100.0 * k.libre / k.total); }
static int nivelEspacio(const Disco &k) {  // por el porcentaje libre: 15 % y 5 %
    if (!k.l.ok || k.total <= 0) return -1;
    double libre = pctLibre(k);
    return libre < 5 ? 2 : libre < 15 ? 1 : 0;
}
// Componente: 0 SoC, 1 memoria interna, 2 bateria, 3 microSD
static int nivel(const Datos &d, int i) {
    return i == 0 ? nivelSoc(d) : i == 1 ? nivelEspacio(d.interna) : i == 2 ? nivelSalud(d) : nivelEspacio(d.sd);
}
static SDL_Color colorNivel(int n, SDL_Color bien) { return n < 0 ? GRIS : n == 0 ? bien : n == 1 ? AMBAR : ROJO; }
static SDL_Color colorBien(int i) { return i == 0 ? AZUL : VERDE; }  // la temperatura buena va en azul

// Se dibuja en las medidas del boceto (680x440), al doble de resolucion para suavizar
static float PX(float x) { return (x * 1.5f + 130) * 2; }
static float PY(float y) { return (y * 1.5f + 30) * 2; }
static void color(SDL_Color c) { SDL_SetRenderDrawColor(ren, c.r, c.g, c.b, 255); }
static SDL_Color mezcla(SDL_Color c) {  // relleno suave del color sobre el fondo
    return { Uint8((c.r + FONDO.r*4)/5), Uint8((c.g + FONDO.g*4)/5), Uint8((c.b + FONDO.b*4)/5), 255 };
}
static void linea(float x1, float y1, float x2, float y2, SDL_Color c) {
    color(c);
    float ax = PX(x1), ay = PY(y1), bx = PX(x2), by = PY(y2);
    float dx = bx - ax, dy = by - ay, n = SDL_sqrtf(dx*dx + dy*dy);
    if (n < 0.01f) return;
    for (float g = -1.5f; g <= 1.5f; g += 0.5f)
        SDL_RenderDrawLineF(ren, ax - dy/n*g, ay + dx/n*g, bx - dy/n*g, by + dx/n*g);
}
static void curva(float x1, float y1, float cx, float cy, float x2, float y2, SDL_Color c) {
    float px = x1, py = y1;
    for (int i = 1; i <= 16; i++) {
        float t = i / 16.0f, u = 1 - t;
        float x = u*u*x1 + 2*u*t*cx + t*t*x2, y = u*u*y1 + 2*u*t*cy + t*t*y2;
        linea(px, py, x, y, c); px = x; py = y;
    }
}
// Rectangulo redondeado: las filas curvas van una a una y la parte recta en un solo bloque,
// todo en una unica orden de dibujo
static void relleno(float x, float y, float w, float h, float r, SDL_Color c) {
    if (w <= 0 || h <= 0) return;
    r = SDL_min(r, SDL_min(w, h) / 2);
    color(c);
    SDL_FRect filas[128];
    int alto = int(h * 3), n = 0;
    bool rectaAntes = false;
    for (int i = 0; i < alto; i++) {
        float f = i / 3.0f, d = f < r ? r - f : (f > h - r ? f - (h - r) : 0);
        bool recta = d <= 0;
        if (recta && rectaAntes) { filas[n-1].h += 1; continue; }
        if (n == 128) { SDL_RenderFillRectsF(ren, filas, n); n = 0; }
        float m = r - SDL_sqrtf(SDL_max(0.0f, r*r - d*d));
        filas[n++] = { PX(x + m), PY(y) + i, PX(x + w - m) - PX(x + m) + 1, 1 };
        rectaAntes = recta;
    }
    if (n > 0) SDL_RenderFillRectsF(ren, filas, n);
}
static void borde(float x, float y, float w, float h, float r, SDL_Color c) {
    float X = x + w, Y = y + h;
    linea(x+r,y, X-r,y, c); linea(X,y+r, X,Y-r, c); linea(X-r,Y, x+r,Y, c); linea(x,Y-r, x,y+r, c);
    curva(X-r,y, X,y, X,y+r, c); curva(X,Y-r, X,Y, X-r,Y, c);
    curva(x+r,Y, x,Y, x,Y-r, c); curva(x,y+r, x,y, x+r,y, c);
}
static void circulo(float x, float y, float r, SDL_Color c) {
    for (int i = 0; i < 40; i++) {
        float a = i * float(M_PI) / 20, b = (i + 1) * float(M_PI) / 20;
        linea(x + r*SDL_cosf(a), y + r*SDL_sinf(a), x + r*SDL_cosf(b), y + r*SDL_sinf(b), c);
    }
}
// Textos ya dibujados: se guardan para no volver a crearlos en cada fotograma.
// Cuando no queda sitio se quita el que lleva mas tiempo sin usarse.
struct TextoListo { u64 clave = 0; SDL_Texture *t = nullptr; int w = 0, h = 0; u32 uso = 0; };
static TextoListo textos[128];
static u32 usoTextos = 0;
static void vaciarTextos() {
    for (TextoListo &e : textos) { if (e.t) SDL_DestroyTexture(e.t); e = TextoListo(); }
}
static const TextoListo *prepararTexto(TTF_Font *f, const char *s, SDL_Color c) {
    s = tr(s);
    u64 k = 14695981039346656037ULL;  // FNV-1a de la letra, el color y el texto
    auto mezclar = [&](u64 v) { k = (k ^ v) * 1099511628211ULL; };
    mezclar(f == grande ? 1 : f == peq ? 2 : 3);
    mezclar(c.r); mezclar(c.g); mezclar(c.b);
    for (const char *p = s; *p; p++) mezclar(Uint8(*p));
    usoTextos++;
    TextoListo *hueco = &textos[0];
    for (TextoListo &e : textos) {
        if (e.t && e.clave == k) { e.uso = usoTextos; return &e; }
        if (e.uso < hueco->uso) hueco = &e;
    }
    SDL_Surface *sf = TTF_RenderUTF8_Blended(f, s, c);
    if (!sf) return nullptr;
    SDL_Texture *t = SDL_CreateTextureFromSurface(ren, sf);
    int w = sf->w, h = sf->h;
    SDL_FreeSurface(sf);
    if (!t) return nullptr;
    if (hueco->t) SDL_DestroyTexture(hueco->t);
    hueco->clave = k; hueco->t = t; hueco->w = w; hueco->h = h; hueco->uso = usoTextos;
    return hueco;
}
// Con anchoMax (en medidas del boceto), un texto demasiado largo se encoge lo justo para caber
static void texto(TTF_Font *f, const char *s, float x, float base, SDL_Color c, bool centro = false, float anchoMax = 0) {
    const TextoListo *e = prepararTexto(f, s, c);
    if (!e) return;
    float z = anchoMax > 0 && e->w > anchoMax * 3 ? anchoMax * 3 / e->w : 1.0f;
    int w = int(e->w * z), h = int(e->h * z);
    SDL_Rect r = { int(PX(x)) - (centro ? w/2 : 0), int(PY(base)) - int(TTF_FontAscent(f) * z), w, h };
    SDL_RenderCopy(ren, e->t, nullptr, &r);
}
// Texto que termina en la posicion "derecha", mida lo que mida
static void textoDerecha(TTF_Font *f, const char *s, float derecha, float base, SDL_Color c) {
    const TextoListo *e = prepararTexto(f, s, c);
    if (e) texto(f, s, derecha - e->w / 3.0f, base, c);
}
// Capa oscura semitransparente para las ventanas que van encima
static void oscurecer() {
    SDL_SetRenderDrawBlendMode(ren, SDL_BLENDMODE_BLEND);
    SDL_SetRenderDrawColor(ren, 0, 0, 0, 150);
    SDL_RenderFillRect(ren, nullptr);
    SDL_SetRenderDrawBlendMode(ren, SDL_BLENDMODE_NONE);
}
// Animaciones
static float segundos() { return SDL_GetTicks() / 1000.0f; }
static float deslizar = 0;  // entrada del menu, de 0 a 1

// Si una lectura falla, el panel dice "Sin lectura" en gris y deja el codigo abajo, en pequeño
static void panel(int i, bool sel, const char *titulo, const char *valor, const char *pie, SDL_Color estado,
                  SDL_Color cValor = BLANCO) {
    float x = (i % 2) ? 460 : 20, y = (i < 2) ? 12 : 352;
    relleno(x, y, 200, 76, 12, TARJETA);
    borde(x, y, 200, 76, 12, sel ? estado : BORDE);
    texto(peq, titulo, x + 14, y + 21, GRIS);
    texto(grande, valor, x + 14, y + 47, cValor, false, 176);
    texto(peq, pie, x + 14, y + 66, GRIS, false, 176);
}
// Panel de error: "Sin lectura" y "Codigo 2XXX-XXXX"
static void panelError(int i, bool sel, const char *titulo, Result rc, SDL_Color estado) {
    char c[24], p[48];
    codigo(c, sizeof c, rc);
    fmt(p, sizeof p, strchr(c, '-') ? "Código %s" : "Dio un %s", tr(c));
    panel(i, sel, titulo, "Sin lectura", p, estado, GRIS);
}
static void panelDisco(int i, bool sel, const char *titulo, const Disco &k, SDL_Color c) {
    if (!k.l.ok) { panelError(i, sel, titulo, k.l.rc, c); return; }
    if (k.total <= 0) { panel(i, sel, titulo, "Sin datos", "El sistema no dio el tamaño", c, GRIS); return; }
    char v[48], p[64];
    fmt(v, sizeof v, "%.1f GB libres", k.libre / GB);
    fmt(p, sizeof p, "de %.1f GB", k.total / GB);
    panel(i, sel, titulo, v, p, c);
    // Barra de espacio usado, a la derecha de "de X GB" y a media altura del texto.
    // Empieza siempre en el mismo sitio (cabe hasta "de 2000.0 GB") para que las dos barras queden alineadas.
    float px = (i % 2) ? 460 : 20, py = (i < 2) ? 12 : 352;
    float x = px + 98, largo = 88;
    relleno(x, py + 60.5f, largo, 3, 1.5f, BORDE);
    float usado = 1 - float(double(k.libre) / k.total);
    relleno(x, py + 60.5f, largo * SDL_clamp(usado, 0.0f, 1.0f), 3, 1.5f, c);
}
static void pieza(float x, float y, float w, float h, SDL_Color c, const char *nombre) {
    relleno(x, y, w, h, 5, mezcla(c));
    borde(x, y, w, h, 5, c);
    texto(peq, nombre, x + w/2, y + h/2 + 4, BLANCO, true);
}
// El marco de la pieza elegida "respira"
static void marco(float x, float y, float w, float h, SDL_Color c) {
    float g = 4 + 1.5f * SDL_sinf(segundos() * 4);
    borde(x - g, y - g, w + 2*g, h + 2*g, 8, c);
}
// Conector en angulo recto con esquinas redondeadas y un punto en la pieza
static void conector(float px, float py, float codo, float fx, float fy, SDL_Color c) {
    float r = 10, sx = fx > px ? 1.0f : -1.0f, sy = codo > py ? 1.0f : -1.0f;
    linea(px, py, px, codo - sy*r, c);
    curva(px, codo - sy*r, px, codo, px + sx*r, codo, c);
    linea(px + sx*r, codo, fx - sx*r, codo, c);
    curva(fx - sx*r, codo, fx, codo, fx, codo + sy*r, c);
    linea(fx, codo + sy*r, fx, fy, c);
    relleno(px - 3, py - 3, 6, 6, 3, c);
    relleno(fx - 3, fy - 3, 6, 6, 3, c);
}

// Punto de luz que viaja por el conector de la pieza elegida
static void pulso(float px, float py, float codo, float fx, float fy, SDL_Color c) {
    float a = SDL_fabsf(codo - py), b = SDL_fabsf(fx - px), e = SDL_fabsf(fy - codo);
    float u = SDL_fmodf(segundos() * 0.7f, 1.0f) * (a + b + e), x = px, y = py;
    if (u < a) y = py + (codo > py ? u : -u);
    else if (u < a + b) { y = codo; x = px + (fx > px ? u - a : a - u); }
    else { x = fx; y = codo + (fy > codo ? u - a - b : a + b - u); }
    relleno(x - 4, y - 4, 8, 8, 4, c);
}

// Menu: el boton va a la izquierda del panel de temperatura
static const float PASO_MENU = 32, INI_MENU = 58;
// Opcion que se lleva con el dedo. Si no se ha movido al soltar, era un toque para elegirla
struct Arrastre { bool activo = false, moviendo = false; SDL_FingerID dedo = 0; float y0 = 0, y = 0; };
static Arrastre arrastre;
static int filaMenu(float y) {  // y en pixeles; -1 si no cae en ninguna
    float f = ((y - 30) / 1.5f - INI_MENU) / PASO_MENU;
    return f >= 0 && f < float(N_OPCIONES) ? int(f) : -1;
}
struct Menu { bool abierto = false, acerca = false, fallos = false, drift = false, historial = false, test = false, informe = false, ajustes = false, pruebas = false, usb = false, preguntas = false, mandos = false; int op = 0; };

static void botonMenu(bool sel) {
    relleno(-50, 31, 37, 37, 9, TARJETA);
    borde(-50, 31, 37, 37, 9, sel ? BLANCO : BORDE);
    for (int i = 0; i < 3; i++) linea(-40, 42 + i*8, -23, 42 + i*8, BLANCO);
}
// Ventana "Acerca de"
static void dibujarAcerca() {
    relleno(40, 20, 600, 400, 14, TARJETA);
    borde(40, 20, 600, 400, 14, BORDE);
    texto(titulo, "Acerca de ToolNx", 70, 60, BLANCO);
    texto(peq, "Qué hace", 70, 92, VERDE);
    texto(peq, "Muestra de un vistazo el estado de tu Switch: batería, temperaturas,", 70, 113, BLANCO);
    texto(peq, "memorias y sticks. En la microSD guarda su historial, sus ajustes y los", 70, 131, BLANCO);
    texto(peq, "informes que pidas. Por USB solo hace de puente: decides tú qué se cambia.", 70, 149, BLANCO);
    texto(peq, "Intención", 70, 182, VERDE);
    texto(peq, "Que cualquiera pueda saber cómo está su consola de forma", 70, 203, BLANCO);
    texto(peq, "sencilla y visual, sin tener que ser un experto.", 70, 221, BLANCO);
    relleno(70, 236, 540, 88, 10, FONDO);
    borde(70, 236, 540, 88, 10, AMBAR);
    texto(peq, "ToolNx es completamente GRATUITA", 340, 261, BLANCO, true);
    texto(peq, "Si la has comprado, es una estafa: reclama tu dinero.", 340, 285, BLANCO, true);
    texto(peq, "Hecha por y para la comunidad.", 340, 309, GRIS, true);
    texto(peq, "Agradecimientos", 70, 350, VERDE);
    texto(peq, "A Sandra, por su colaboración como tester  ·  TikTok: @sandrazombie24", 70, 371, BLANCO);
    char pie[64];
    fmt(pie, sizeof pie, "%s  ·  by kraon  ·  B: volver", VERSION);
    texto(peq, pie, 340, 403, GRIS, true);
}
// ---------- Apartado "Fallos": que lectura ha fallado, por que y que hacer ----------
enum { F_TEMP, F_BATERIA, F_INTERNA, F_SD, F_SISTEMA, F_AMS };
struct Fallo { const char *nombre; Result rc; int tipo; };
static const int MAX_FALLOS = 6;
static int listarFallos(const Datos &d, Fallo *f) {
    int n = 0;
    if (!d.soc_l.ok) f[n++] = { "Temperatura del SoC", d.soc_l.rc, F_TEMP };
    else if (!d.placa_l.ok) f[n++] = { "Temperatura de la placa", d.placa_l.rc, F_TEMP };
    if (!d.salud_l.ok) f[n++] = { "Salud de la batería", d.salud_l.rc, F_BATERIA };
    else if (!d.carga_l.ok) f[n++] = { "Carga de la batería", d.carga_l.rc, F_BATERIA };
    // Tambien cuenta como fallo que el sistema responda bien pero no de el tamaño (codigo 0)
    if (!d.interna.l.ok || d.interna.total <= 0) f[n++] = { "Memoria interna", d.interna.l.rc, F_INTERNA };
    if (!d.sd.l.ok || d.sd.total <= 0) f[n++] = { "microSD", d.sd.l.rc, F_SD };
    if (R_FAILED(rcFw)) f[n++] = { "Versión de firmware", rcFw, F_SISTEMA };
    else if (R_FAILED(rcModelo)) f[n++] = { "Modelo de consola", rcModelo, F_SISTEMA };
    if (R_FAILED(rcAms)) f[n++] = { "Versión de Atmosphère", rcAms, F_AMS };
    return n;
}
struct Motivo { const char *motivo, *solucion; };
static Motivo explicar(const Fallo &f) {
    if (f.rc == RC_IMPOSIBLE)
        return { "La consola dio un valor imposible y ToolNx no lo enseña.",
                 "Vuelve a abrir ToolNx. Si se repite, avísanos y di qué modelo tienes." };
    // Primero, codigos conocidos que tienen la misma causa en cualquier lectura
    if (R_MODULE(f.rc) == 21 && R_DESCRIPTION(f.rc) == 8)  // sm: sin permiso
        return { "El sistema no dejó a ToolNx usar este servicio (falta de permiso).",
                 "Abre ToolNx desde un juego manteniendo R, no desde el Álbum." };
    if (R_MODULE(f.rc) == 21 && R_DESCRIPTION(f.rc) == 7)  // sm: el servicio no existe
        return { "Este servicio no existe en tu versión de firmware.",
                 "Actualiza Atmosphère y ToolNx. Si sigue igual, repórtalo con el código." };
    if (f.rc == MAKERESULT(Module_Libnx, LibnxError_IncompatSysVer))
        return { "Esta lectura no está disponible en tu versión de firmware.",
                 "Es normal en firmwares antiguos. El resto de datos sigue siendo válido." };
    // Si no, la causa mas probable segun lo que se estaba leyendo
    switch (f.tipo) {
    case F_TEMP:    return { "El sensor de temperatura no respondió.",
                             "Vuelve a abrir ToolNx. Si sigue igual, repórtalo con el código." };
    case F_BATERIA: return { "El servicio de batería del sistema no respondió.",
                             "Vuelve a abrir ToolNx. Si sigue igual, repórtalo con el código." };
    case F_INTERNA: return { "No se pudo consultar el espacio de la memoria interna.",
                             "Mira el espacio en Configuración > Gestión de datos." };
    case F_SD:      return { "No se pudo consultar el espacio de la microSD.",
                             "Comprueba que está bien insertada y que la consola la reconoce." };
    case F_SISTEMA: return { "No se pudieron leer los ajustes del sistema.",
                             "Vuelve a abrir ToolNx. Si sigue igual, repórtalo con el código." };
    default:        return { "No se detectó la versión de Atmosphère.",
                             "ToolNx está pensado para Atmosphère: con otro CFW este dato no sale." };
    }
}
static void dibujarFallos(const Datos &d) {
    relleno(40, 10, 600, 420, 14, TARJETA);
    borde(40, 10, 600, 420, 14, BORDE);
    texto(titulo, "Fallos de lectura", 70, 50, BLANCO);
    Fallo f[MAX_FALLOS];
    int n = listarFallos(d, f);
    if (n == 0) {
        relleno(70, 80, 540, 52, 10, FONDO);
        relleno(88, 102, 8, 8, 4, VERDE);
        texto(peq, "No hay fallos: todas las lecturas han funcionado.", 106, 111, BLANCO);
    } else {
        texto(peq, "Lecturas que no han funcionado, su motivo probable y qué hacer.", 70, 74, GRIS);
        float paso = n <= 5 ? 58 : 50;
        for (int i = 0; i < n; i++) {
            float y = 110 + i * paso;
            char c[24], l[96], s[128];
            codigo(c, sizeof c, f[i].rc);
            if (f[i].rc == RC_IMPOSIBLE) fmt(l, sizeof l, "%s  ·  %s", tr(f[i].nombre), tr(c));
            else if (R_FAILED(f[i].rc)) fmt(l, sizeof l, "%s  ·  código %s", tr(f[i].nombre), c);
            else fmt(l, sizeof l, "%s  ·  sin datos de tamaño", tr(f[i].nombre));
            Motivo m = explicar(f[i]);
            fmt(s, sizeof s, "Qué hacer: %s", tr(m.solucion));
            relleno(72, y - 9, 8, 8, 4, AMBAR);
            texto(peq, l, 90, y, BLANCO);
            texto(peq, m.motivo, 90, y + 18, GRIS, false, 534);
            texto(peq, s, 90, y + 35, GRIS, false, 534);
        }
    }
    char pie[48];
    fmt(pie, sizeof pie, "%s  ·  B: volver", VERSION);
    texto(peq, pie, 340, 421, GRIS, true);
}

// ---------- Prueba de drift ----------
// Lee lo mismo que reciben los juegos; no cambia la calibracion. Va en tres pasos:
// 1) sticks sueltos, 2) vueltas por el borde y 3) empujar y soltar en las cuatro direcciones,
// porque muchos sticks gastados solo fallan al volver al centro.
// Todo se cuenta en fotogramas: si la app se pausa (boton HOME), la prueba espera.
enum { P_LISTO, P_SUELTA, P_REPOSO, P_VUELTAS, P_EMPUJES, P_FIN };
static const int ESPERA = 90, REPOSO = 300, ASENTAR = 12, MEDIR = 10, REBOTE = 5, SECTORES = 16, ESTELA = 20;
struct Stick {
    bool hay = false;
    float x = 0, y = 0;                 // de -1 a 1, con Y hacia arriba
    float px[REPOSO] = {}, py[REPOSO] = {};
    float tx[ESTELA] = {}, ty[ESTELA] = {};  // ultimas posiciones, para la estela
    int te = 0;
    bool enReposo = false;              // ya se ha medido suelto
    float mx = 0, my = 0, temblor = 0;  // punto medio suelto y lo mas que se aleja de el
    float alcance[SECTORES] = {};       // hasta donde llega en cada trozo del borde
    float angulo = 0, giro = 0;         // para contar las vueltas
    bool girando = false;
    int fase = 0, dir = 0, n = 0;       // empujes: 0 esperando, 1 empujado, 2 soltado
    float sx = 0, sy = 0, tope = 0;     // suma de lo medido y lo mas lejos del empuje
    int medidos = 0;
    bool vuelto[4] = {};                // derecha, arriba, izquierda, abajo
    float vx[4] = {}, vy[4] = {};       // donde se queda al soltarlo desde cada lado
};
struct Prueba { int paso = P_LISTO, n = 0; Stick s[2]; };
static Prueba prueba;
static Prueba ultimoDrift;     // la ultima terminada, para el informe
static bool hayDrift = false;

static float modulo(float x, float y) { return SDL_sqrtf(x*x + y*y); }
static int pct(float v) { return int(std::round(v * 100)); }
static int nivelDesvio(int p) { return p < 5 ? 0 : p < 15 ? 1 : 2; }
static int nivelAlcance(int p) { return p >= 90 ? 0 : p >= 75 ? 1 : 2; }

static void siguientePaso() {
    Prueba &p = prueba;
    p.n = 0;
    p.paso++;
    if (p.paso == P_FIN) { ultimoDrift = p; hayDrift = true; }
}
static void empezarPrueba() {
    prueba = Prueba();
    prueba.paso = P_SUELTA;
}
static bool vueltasHechas(const Stick &s) {
    for (float a : s.alcance) if (a < 0.5f) return false;
    return s.giro >= 4 * float(M_PI);  // dos vueltas
}
static bool empujesHechos(const Stick &s) { return s.vuelto[0] && s.vuelto[1] && s.vuelto[2] && s.vuelto[3]; }

static void medirVueltas(Stick &s) {
    float r = modulo(s.x, s.y);
    if (r < 0.5f) { s.girando = false; return; }
    float a = SDL_atan2f(s.y, s.x);
    int k = int(std::round(a * SECTORES / (2 * float(M_PI)))) & (SECTORES - 1);
    s.alcance[k] = SDL_max(s.alcance[k], SDL_min(r, 1.0f));
    if (s.girando) {
        float d = a - s.angulo;
        if (d > float(M_PI)) d -= 2 * float(M_PI);
        if (d < -float(M_PI)) d += 2 * float(M_PI);
        s.giro += SDL_fabsf(d);
    }
    s.angulo = a;
    s.girando = true;
}
static void guardarEmpuje(Stick &s) {
    float vx = s.sx / s.medidos, vy = s.sy / s.medidos;
    // Si se repite un lado, se guarda el peor resultado
    if (!s.vuelto[s.dir] || modulo(vx, vy) > modulo(s.vx[s.dir], s.vy[s.dir])) { s.vx[s.dir] = vx; s.vy[s.dir] = vy; }
    s.vuelto[s.dir] = true;
    s.fase = 0;
}
static void medirEmpujes(Stick &s) {
    float r = modulo(s.x, s.y);
    if (s.fase == 2) {
        s.n++;
        if (r >= 0.5f) {
            if (s.n <= REBOTE) return;                // rebote del muelle, no un empuje nuevo
            if (s.medidos >= 3) guardarEmpuje(s);     // ha empujado pronto, pero ya hay medida
            s.fase = 0;
        } else {
            // Solo cuenta lo que se mide con el stick parado. Si tiembla y no llega a pararse,
            // al cabo de un momento se acepta mas movimiento, pero nunca el inicio de otro empuje
            int antes = (s.te + ESTELA - 2) % ESTELA;
            float cambio = modulo(s.x - s.tx[antes], s.y - s.ty[antes]);
            if (s.n < 3 || cambio > (s.n < ASENTAR ? 0.02f : 0.08f)) return;
            s.sx += s.x; s.sy += s.y;
            if (++s.medidos == MEDIR) guardarEmpuje(s);
            return;
        }
    }
    if (r >= 0.6f) {
        if (s.fase != 1) { s.fase = 1; s.tope = 0; }
        if (r >= s.tope - 0.02f) {  // la direccion es la del punto mas lejano, no la del camino de vuelta
            s.tope = SDL_max(s.tope, r);
            s.dir = int(std::round(SDL_atan2f(s.y, s.x) * 2 / float(M_PI))) & 3;
        }
    } else if (s.fase == 1 && r < 0.5f) {
        s.fase = 2; s.n = s.medidos = 0; s.sx = s.sy = 0;
    }
}
static void terminarReposo(Stick &s) {
    s.mx = s.my = s.temblor = 0;
    for (int i = 0; i < REPOSO; i++) { s.mx += s.px[i] / REPOSO; s.my += s.py[i] / REPOSO; }
    for (int i = 0; i < REPOSO; i++) s.temblor = SDL_max(s.temblor, modulo(s.px[i] - s.mx, s.py[i] - s.my));
    s.enReposo = true;
}
// Que lados del mando hay: con un solo Joy-Con falta uno
static void sticksConectados(const PadState &pad, bool hay[2]) {
    u32 estilo = padGetStyleSet(&pad), at = padGetAttributes(&pad);
    hay[0] = hay[1] = false;
    if (!padIsConnected(&pad)) return;
    bool izq = at & HidNpadAttribute_IsLeftConnected, der = at & HidNpadAttribute_IsRightConnected;
    if (estilo == HidNpadStyleTag_NpadJoyLeft) hay[0] = true;
    else if (estilo == HidNpadStyleTag_NpadJoyRight) hay[1] = true;
    else if ((estilo & HidNpadStyleTag_NpadFullKey) || (!izq && !der)) hay[0] = hay[1] = true;
    else { hay[0] = izq; hay[1] = der; }
}
// Se llama una vez por fotograma mientras la ventana esta abierta
static void actualizarPrueba(const PadState &pad) {
    Prueba &p = prueba;
    bool hay[2];
    sticksConectados(pad, hay);
    // Si se conecta o desconecta un mando a medias, hay que volver a empezar
    if (hay[0] != p.s[0].hay || hay[1] != p.s[1].hay) {
        p = Prueba();
        p.s[0].hay = hay[0]; p.s[1].hay = hay[1];
    }
    for (int i = 0; i < 2; i++) {
        HidAnalogStickState e = padGetStickPos(&pad, i);
        p.s[i].x = hay[i] ? e.x / float(JOYSTICK_MAX) : 0;
        p.s[i].y = hay[i] ? e.y / float(JOYSTICK_MAX) : 0;
        p.s[i].tx[p.s[i].te] = p.s[i].x; p.s[i].ty[p.s[i].te] = p.s[i].y;
        p.s[i].te = (p.s[i].te + 1) % ESTELA;
    }
    bool hecho = true;
    switch (p.paso) {
    case P_SUELTA:
        if (++p.n >= ESPERA) siguientePaso();
        break;
    case P_REPOSO:
        for (Stick &s : p.s) { s.px[p.n] = s.x; s.py[p.n] = s.y; }
        if (++p.n < REPOSO) break;
        for (Stick &s : p.s) if (s.hay) terminarReposo(s);
        siguientePaso();
        break;
    case P_VUELTAS:
        for (Stick &s : p.s) if (s.hay) { medirVueltas(s); hecho = hecho && vueltasHechas(s); }
        if (hecho) siguientePaso();
        break;
    case P_EMPUJES:
        for (Stick &s : p.s) if (s.hay) { medirEmpujes(s); hecho = hecho && empujesHechos(s); }
        if (hecho) siguientePaso();
        break;
    }
}
// Boton A: empezar, saltar un paso que no se pueda completar o repetir
static void avanzarPrueba() {
    if (!prueba.s[0].hay && !prueba.s[1].hay) return;
    if (prueba.paso == P_LISTO || prueba.paso == P_FIN) {
        bool a = prueba.s[0].hay, b = prueba.s[1].hay;
        empezarPrueba();
        prueba.s[0].hay = a; prueba.s[1].hay = b;
    } else if (prueba.paso == P_VUELTAS || prueba.paso == P_EMPUJES) siguientePaso();
}

// Resultado de un stick. Los porcentajes ya van redondeados; -1 es "sin medir"
struct Resultado { int reposo = -1, vuelta = -1, temblor = -1, alcance = -1; float vx = 0, vy = 0; int nivel = -1; };
static Resultado resultado(const Stick &s) {
    Resultado r;
    if (!s.enReposo) return r;
    r.reposo = pct(modulo(s.mx, s.my));
    r.temblor = pct(s.temblor);
    r.nivel = SDL_max(nivelDesvio(r.reposo), nivelDesvio(r.temblor));
    for (int i = 0; i < 4; i++) if (s.vuelto[i]) {
        int v = pct(modulo(s.vx[i], s.vy[i]));
        if (v > r.vuelta) { r.vuelta = v; r.vx = s.vx[i]; r.vy = s.vy[i]; }
    }
    if (r.vuelta >= 0) r.nivel = SDL_max(r.nivel, nivelDesvio(r.vuelta));
    if (vueltasHechas(s)) {  // el peor trozo del borde
        float peor = 1;
        for (float a : s.alcance) peor = SDL_min(peor, a);
        r.alcance = pct(peor);
        r.nivel = SDL_max(r.nivel, nivelAlcance(r.alcance));
    }
    return r;
}
static const char *haciaDonde(float x, float y) {
    if (SDL_fabsf(x) > SDL_fabsf(y)) return x > 0 ? "derecha" : "izquierda";
    return y > 0 ? "arriba" : "abajo";
}
static const char *consejoPrueba(const Resultado *r) {
    int desvio = 0, alcance = 0;
    bool dedo = false, falta = false;
    for (int i = 0; i < 2; i++) {
        if (!prueba.s[i].hay) continue;
        if (r[i].reposo >= 50) dedo = true;
        if (r[i].vuelta < 0 || r[i].alcance < 0 || !empujesHechos(prueba.s[i])) falta = true;
        desvio = SDL_max(desvio, SDL_max(nivelDesvio(r[i].reposo), SDL_max(nivelDesvio(r[i].temblor), nivelDesvio(r[i].vuelta))));
        if (r[i].alcance >= 0) alcance = SDL_max(alcance, nivelAlcance(r[i].alcance));
    }
    if (dedo) return "Desvío muy alto: ¿tenías un dedo en el stick? Suéltalos y repite.";
    if (desvio == 2) return "Hay drift. Calibra los sticks; si sigue igual, toca limpiarlos o cambiarlos.";
    if (desvio == 1) return "Hay un desvío pequeño. Calibra los sticks en Configuración y repite.";
    if (alcance > 0) return "Sin drift, pero no llega bien a todo el borde. Prueba a calibrar.";
    if (falta) return "Sin drift en lo que se ha medido, pero has saltado algún paso.";
    return "No se ha detectado drift.";
}
static SDL_Color entre(SDL_Color a, SDL_Color b, float t) {  // t = 0 es a, t = 1 es b
    return { Uint8(a.r + (b.r - a.r) * t), Uint8(a.g + (b.g - a.g) * t), Uint8(a.b + (b.b - a.b) * t), 255 };
}
static void disco(float x, float y, float r, SDL_Color c) { relleno(x - r, y - r, 2*r, 2*r, r, c); }
static void aro(float x, float y, float r, float grosor, SDL_Color c, SDL_Color dentro) {
    disco(x, y, r, c);
    disco(x, y, r - grosor, dentro);
}
// Los tres pasos, unidos por una linea como los conectores de la pantalla principal
static void dibujarPasos() {
    static const char *NOMBRES[] = {"Sueltos", "Vueltas", "Soltar"};
    const Prueba &p = prueba;
    int actual = p.paso == P_LISTO ? -1 : p.paso <= P_REPOSO ? 0 : p.paso == P_VUELTAS ? 1 : p.paso == P_EMPUJES ? 2 : 3;
    linea(430, 40, 580, 40, BORDE);
    if (actual > 0) linea(430, 40, 430 + 75 * SDL_min(actual, 2), 40, VERDE);
    for (int i = 0; i < 3; i++) {
        float x = 430 + 75 * i;
        bool hecho = i < actual;
        if (hecho) for (const Stick &s : p.s)  // un paso saltado se queda en gris
            if (s.hay && ((i == 1 && !vueltasHechas(s)) || (i == 2 && !empujesHechos(s)))) hecho = false;
        if (i == actual) disco(x, 40, 13 + 1.5f * SDL_sinf(segundos() * 4), mezcla(VERDE));
        aro(x, 40, 10, 1.5f, hecho || i == actual ? VERDE : i < actual ? GRIS : BORDE, hecho ? mezcla(VERDE) : TARJETA);
        char n[12];
        fmt(n, sizeof n, "%d", i + 1);
        texto(peq, n, x, 44.5f, hecho || i == actual ? BLANCO : GRIS, true);
        texto(peq, NOMBRES[i], x, 67, i == actual ? BLANCO : GRIS, true);
    }
}
// El stick visto desde arriba, con su recorrido, su estela y el anillo del borde
static void dibujarStick(const Stick &s, float cx, float cy, float R) {
    disco(cx, cy, R, TARJETA);
    circulo(cx, cy, R, BORDE);
    if (!s.hay) { texto(peq, "No conectado", cx, cy + 4, GRIS, true); return; }
    for (int i = 0; i < 24; i++) {  // media distancia, a rayas
        float a = i * float(M_PI) / 12, b = a + 0.12f;
        linea(cx + R/2*SDL_cosf(a), cy + R/2*SDL_sinf(a), cx + R/2*SDL_cosf(b), cy + R/2*SDL_sinf(b), BORDE);
    }
    linea(cx - R, cy, cx + R, cy, BORDE);
    linea(cx, cy - R, cx, cy + R, BORDE);
    const float paso = 2 * float(M_PI) / SECTORES;
    if (prueba.paso >= P_VUELTAS) for (int k = 0; k < SECTORES; k++) {  // borde recorrido
        SDL_Color c = s.alcance[k] < 0.5f ? BORDE : colorNivel(nivelAlcance(pct(s.alcance[k])), VERDE);
        for (int j = 0; j < 3; j++) {
            float a = (k - 0.40f + j * 0.267f) * paso, b = a + 0.267f * paso;
            for (float r = R + 4; r <= R + 6; r += 1)
                linea(cx + r*SDL_cosf(a), cy - r*SDL_sinf(a), cx + r*SDL_cosf(b), cy - r*SDL_sinf(b), c);
        }
    }
    if (prueba.paso == P_EMPUJES) {  // una flecha por cada lado
        static const float dx[] = {1,0,-1,0}, dy[] = {0,-1,0,1};
        for (int k = 0; k < 4; k++) {
            SDL_Color c = s.vuelto[k] ? colorNivel(nivelDesvio(pct(modulo(s.vx[k], s.vy[k]))), VERDE) : GRIS;
            float px = cx + dx[k]*(R+17), py = cy + dy[k]*(R+17);
            if (!s.vuelto[k]) c = entre(BORDE, BLANCO, 0.5f + 0.5f * SDL_sinf(segundos() * 5));  // las que faltan laten
            for (int m = 0; m < 2; m++) for (int l = -1; l <= 1; l += 2)
                linea(px - dx[k]*m, py - dy[k]*m, px - dx[k]*(5+m) + dy[k]*l*6, py - dy[k]*(5+m) + dx[k]*l*6, c);
        }
    }
    float r = modulo(s.x, s.y), z = R / SDL_max(r, 1.0f);
    for (int i = 0; i < ESTELA; i++) {  // de la posicion mas vieja a la mas nueva
        int k = (s.te + i) % ESTELA;
        float m = R / SDL_max(modulo(s.tx[k], s.ty[k]), 1.0f), t = float(i) / ESTELA;
        disco(cx + s.tx[k]*m, cy - s.ty[k]*m, 1 + 3*t, entre(TARJETA, AZUL, t * 0.6f));
    }
    // La seta del stick
    bool suelto = prueba.paso == P_SUELTA || prueba.paso == P_REPOSO;
    SDL_Color c = suelto ? colorNivel(nivelDesvio(pct(r)), VERDE) : AZUL;
    float x = cx + s.x*z, y = cy - s.y*z;
    aro(x, y, 14, 1.5f, c, mezcla(c));
    aro(x, y, 8, 1, c, entre(FONDO, c, 0.35f));
}
// Lupa del centro: hasta el 20 %, con las zonas bien, regular y mal
static void dibujarLupa(const Stick &s, float cx, float cy, float R) {
    const float K = R / 0.20f;
    disco(cx, cy, R, mezcla(ROJO));
    disco(cx, cy, 0.15f * K, mezcla(AMBAR));
    disco(cx, cy, 0.05f * K, mezcla(VERDE));
    linea(cx - R, cy, cx + R, cy, BORDE);
    linea(cx, cy - R, cx, cy + R, BORDE);
    circulo(cx, cy, R, GRIS);
    // Donde ha estado mientras se media suelto
    int n = prueba.paso == P_REPOSO ? prueba.n : s.enReposo ? REPOSO : 0;
    for (int i = 0; i < n; i += 5) {
        float r = modulo(s.px[i], s.py[i]);
        if (r <= 0.19f) disco(cx + s.px[i]*K, cy - s.py[i]*K, 1.5f, entre(FONDO, colorNivel(nivelDesvio(pct(r)), VERDE), 0.7f));
    }
    // En el resultado, el punto medio; mientras se mide, donde esta ahora
    bool fin = prueba.paso == P_FIN;
    float x = fin ? s.mx : s.x, y = fin ? s.my : s.y, r = modulo(x, y);
    if (fin && !s.enReposo) return;
    if (r > 0.19f) { x *= 0.19f / r; y *= 0.19f / r; }  // fuera de la lupa: se queda en el borde
    aro(cx + x*K, cy - y*K, 4, 1.2f, BLANCO, colorNivel(nivelDesvio(pct(r)), VERDE));
}
// Barra de un eje, desde el centro hacia el lado al que se mueve
static void dibujarEje(float x, float y, const char *nombre, float v) {
    const float ancho = 170;
    v = SDL_clamp(v, -1.0f, 1.0f);
    texto(peq, nombre, x, y + 4, GRIS);
    relleno(x + 16, y - 2, ancho, 4, 2, BORDE);
    float medio = x + 16 + ancho/2, largo = SDL_fabsf(v) * ancho/2;
    if (largo > 0.5f) relleno(v > 0 ? medio : medio - largo, y - 2, largo, 4, 2, AZUL);
    relleno(medio - 0.75f, y - 5, 1.5f, 10, 0.7f, GRIS);
    char t[16];
    fmt(t, sizeof t, "%+d %%", pct(v));
    textoDerecha(peq, t, x + 242, y + 4, BLANCO);
}
// Una medida con su barra: las zonas apagadas son los limites y la parte viva es el valor
static void dibujarMedida(float x, float y, const char *nombre, int v, bool borde, const char *hacia) {
    const float ancho = 242;
    int nivel = v < 0 ? -1 : borde ? nivelAlcance(v) : nivelDesvio(v);
    SDL_Color c = colorNivel(nivel, VERDE);
    char t[48];
    if (v < 0) fmt(t, sizeof t, "sin medir");
    else if (hacia && nivel > 0) fmt(t, sizeof t, "%d %% %s", v, tr(hacia));
    else fmt(t, sizeof t, "%d %%", v);
    texto(peq, nombre, x, y, GRIS);
    textoDerecha(peq, t, x + ancho, y, nivel == 0 ? BLANCO : c);
    // Desvio: de 0 a 30 %. Borde: de 0 a 100 %
    float l1 = borde ? 0.75f : 5 / 30.0f, l2 = borde ? 0.90f : 15 / 30.0f;
    relleno(x, y + 6, ancho * l1 - 1, 4, 1, mezcla(borde ? ROJO : VERDE));
    relleno(x + ancho * l1, y + 6, ancho * (l2 - l1) - 1, 4, 1, mezcla(AMBAR));
    relleno(x + ancho * l2, y + 6, ancho * (1 - l2), 4, 1, mezcla(borde ? VERDE : ROJO));
    if (v > 0) relleno(x, y + 6, ancho * SDL_min(v / (borde ? 100.0f : 30.0f), 1.0f), 4, 1, c);
}
static void dibujarDrift() {
    const Prueba &p = prueba;
    bool alguno = p.s[0].hay || p.s[1].hay, fin = p.paso == P_FIN;
    relleno(40, 10, 600, 420, 14, TARJETA);
    borde(40, 10, 600, 420, 14, BORDE);
    texto(titulo, "Prueba de drift", 70, 48, BLANCO);
    dibujarPasos();

    static const char *NOMBRES[] = {"Stick izquierdo", "Stick derecho"};
    static const char *ESTADOS[] = {"bien", "regular", "mal"};
    if (fin) {
        Resultado r[2];
        int peor = -1;
        for (int i = 0; i < 2; i++) {
            const Stick &s = p.s[i];
            if (s.hay) r[i] = resultado(s);
            float x = i ? 350 : 60;
            SDL_Color c = s.hay ? colorNivel(r[i].nivel, VERDE) : BORDE;
            relleno(x, 80, 270, 252, 12, FONDO);
            borde(x, 80, 270, 252, 12, c);
            texto(peq, NOMBRES[i], x + 14, 102, s.hay ? BLANCO : GRIS);
            if (!s.hay) { dibujarStick(s, x + 135, 206, 46); continue; }
            peor = SDL_max(peor, r[i].nivel);
            relleno(x + 190, 88, 66, 20, 10, mezcla(c));  // etiqueta con el resultado
            texto(peq, r[i].nivel < 0 ? "sin medir" : ESTADOS[r[i].nivel], x + 223, 102.5f, c, true, 60);
            dibujarStick(s, x + 72, 164, 42);
            dibujarLupa(s, x + 198, 164, 42);
            dibujarMedida(x + 14, 232, "Suelto", r[i].reposo, false, haciaDonde(s.mx, s.my));
            dibujarMedida(x + 14, 257, "Al soltarlo", r[i].vuelta, false, haciaDonde(r[i].vx, r[i].vy));
            dibujarMedida(x + 14, 282, "Temblor", r[i].temblor, false, nullptr);
            dibujarMedida(x + 14, 307, "Llega al borde", r[i].alcance, true, nullptr);
        }
        SDL_Color c = colorNivel(peor, VERDE);
        relleno(60, 342, 560, 32, 10, FONDO);
        borde(60, 342, 560, 32, 10, c);
        disco(78, 358, 4, c);
        texto(peq, consejoPrueba(r), 92, 362.5f, BLANCO, false, 515);
        texto(peq, "Valores orientativos, no son cifras oficiales de Nintendo.", 340, 393, GRIS, true, 560);
    } else {
        const char *a = "", *b = "";
        switch (p.paso) {
        case P_LISTO:
            a = alguno ? "Mide si los sticks se mueven solos o no vuelven bien al centro." : "Conecta un mando con sticks para empezar.";
            b = "Lee lo mismo que reciben los juegos. No cambia la calibración."; break;
        case P_SUELTA:  a = "Suelta los dos sticks."; b = "La medición empieza enseguida."; break;
        case P_REPOSO:  a = "No toques los sticks."; b = "Midiendo si se mueven solos..."; break;
        case P_VUELTAS: a = "Da dos vueltas completas con cada stick, pegado al borde."; b = "El anillo se va coloreando por donde pasas."; break;
        case P_EMPUJES: a = "Empuja cada stick a un lado y suéltalo de golpe."; b = "Repite hacia las flechas que parpadean, hasta que no quede ninguna."; break;
        }
        texto(peq, a, 340, 94, BLANCO, true, 560);
        texto(peq, b, 340, 112, GRIS, true, 560);
        for (int i = 0; i < 2; i++) {
            const Stick &s = p.s[i];
            float x = i ? 350 : 60;
            bool hecho = s.hay && ((p.paso == P_VUELTAS && vueltasHechas(s)) || (p.paso == P_EMPUJES && empujesHechos(s)));
            relleno(x, 124, 270, 236, 12, FONDO);
            borde(x, 124, 270, 236, 12, hecho ? VERDE : BORDE);
            texto(peq, NOMBRES[i], x + 14, 146, s.hay ? BLANCO : GRIS);
            if (!s.hay) { dibujarStick(s, x + 135, 236, 54); continue; }
            if (hecho) textoDerecha(peq, "hecho", x + 256, 146, VERDE);
            else if (p.paso == P_EMPUJES) {  // que hacer ahora con este stick
                char t[24];
                int faltan = 0;
                for (bool v : s.vuelto) if (!v) faltan++;
                fmt(t, sizeof t, faltan == 1 ? "falta %d" : "faltan %d", faltan);
                textoDerecha(peq, s.fase == 1 ? "suéltalo" : s.fase == 2 ? "midiendo..." : t, x + 256, 146,
                             s.fase == 1 ? BLANCO : s.fase == 2 ? AZUL : GRIS);
            }
            // Las dos lineas finas unen el centro del stick con su ampliacion
            linea(x + 92, 226, x + 210, 188, BORDE);
            linea(x + 92, 242, x + 210, 264, BORDE);
            dibujarStick(s, x + 88, 234, 54);
            dibujarLupa(s, x + 214, 226, 38);
            texto(peq, "Centro", x + 214, 284, GRIS, true);
            dibujarEje(x + 14, 324, "X", s.x);
            dibujarEje(x + 14, 344, "Y", s.y);
        }
        if (p.paso == P_SUELTA || p.paso == P_REPOSO) {
            relleno(60, 374, 560, 5, 2.5f, BORDE);
            if (p.paso == P_REPOSO) relleno(60, 374, 560.0f * p.n / REPOSO, 5, 2.5f, VERDE);
        }
    }
    const char *pie = !alguno || p.paso == P_SUELTA || p.paso == P_REPOSO ? "B: volver"
        : p.paso == P_LISTO ? "A: empezar     B: volver" : fin ? "A: repetir     B: volver" : "A: saltar este paso     B: volver";
    texto(peq, pie, 340, 416, GRIS, true);
}

// ---------- Historial de bateria ----------
// Un registro por dia: la primera vez que se abre ToolNx (o esta ventana) ese dia.
// Solo se apunta la salud del chip: la del sistema se mide de otra forma y dejaria escalones.
// Es lo unico que la app escribe, y solo añade lineas al final: "2026-12-22;98.9;75" (fecha;salud;carga)
static const char *RUTA_HISTORIAL = "sdmc:/switch/ToolNx/historial.csv";
struct Registro { int dia; float salud; int carga; };  // dia: numero de dias desde 1970
static const int MAX_REGISTROS = 4000;                 // unos 11 años
static Registro registros[MAX_REGISTROS];
static int nRegistros = 0;
static bool historialLeido = false;
enum { H_BIEN, H_SIN_FECHA, H_SIN_LECTURA, H_SIN_ESCRIBIR };
static int estadoHistorial = H_BIEN;
static int periodo = 0;  // 0: 30 dias, 1: un año, 2: todo

static int diaDesdeFecha(int a, int m, int d) {
    a -= m <= 2;
    int era = a / 400, y = a - era * 400, x = (153 * (m + (m > 2 ? -3 : 9)) + 2) / 5 + d - 1;
    return era * 146097 + y * 365 + y / 4 - y / 100 + x - 719468;
}
static void fechaDesdeDia(int n, int &a, int &m, int &d) {
    n += 719468;
    int era = n / 146097, e = n - era * 146097, y = (e - e / 1460 + e / 36524 - e / 146096) / 365;
    int x = e - (365 * y + y / 4 - y / 100), p = (5 * x + 2) / 153;
    d = x - (153 * p + 2) / 5 + 1;
    m = p < 10 ? p + 3 : p - 9;
    a = y + era * 400 + (m <= 2);
}
static int hoy() {  // 0 si el reloj de la consola no esta puesto
    time_t t = time(nullptr);
    struct tm f;
    if (t <= 0 || !localtime_r(&t, &f) || f.tm_year + 1900 < 2017) return 0;
    return diaDesdeFecha(f.tm_year + 1900, f.tm_mon + 1, f.tm_mday);
}
static bool hayRegistro(int dia) {
    for (int i = nRegistros - 1; i >= 0; i--) if (registros[i].dia == dia) return true;
    return false;
}
static void anotar(const Registro &r) {
    if (hayRegistro(r.dia)) return;
    if (nRegistros == MAX_REGISTROS) {  // lleno: se olvida el mas antiguo (en el archivo sigue estando)
        for (int i = 1; i < nRegistros; i++) registros[i-1] = registros[i];
        nRegistros--;
    }
    int i = nRegistros++;  // en orden de fecha, aunque se haya cambiado el reloj
    for (; i > 0 && registros[i-1].dia > r.dia; i--) registros[i] = registros[i-1];
    registros[i] = r;
}
static void leerHistorial() {
    historialLeido = true;
    nRegistros = 0;
    FILE *f = fopen(RUTA_HISTORIAL, "r");
    if (!f) return;  // la primera vez no existe
    char l[96];
    while (fgets(l, sizeof l, f)) {  // las lineas que no se entiendan se saltan
        int a, m, d, carga;
        float salud;
        if (sscanf(l, "%d-%d-%d;%f;%d", &a, &m, &d, &salud, &carga) != 5) continue;
        if (a < 2017 || a > 2200 || m < 1 || m > 12 || d < 1 || d > 31 || !(salud > 0 && salud <= 150)) continue;
        anotar({ diaDesdeFecha(a, m, d), salud, carga });
    }
    fclose(f);
}
static void registrarHoy(const Datos &d) {
    if (!historialLeido) leerHistorial();
    int dia = hoy();
    estadoHistorial = !dia ? H_SIN_FECHA : !d.saludChip || !d.carga_l.ok || !(d.saludExacta > 0) ? H_SIN_LECTURA : H_BIEN;
    if (estadoHistorial != H_BIEN || hayRegistro(dia)) return;
    mkdir("sdmc:/switch", 0777);
    mkdir("sdmc:/switch/ToolNx", 0777);
    FILE *f = fopen(RUTA_HISTORIAL, "a");
    int a, m, dd;
    fechaDesdeDia(dia, a, m, dd);
    // El salto de linea va delante: si la ultima linea quedo cortada, no se mezcla con esta
    bool bien = f && fprintf(f, "\n%04d-%02d-%02d;%.1f;%u", a, m, dd, d.saludExacta, unsigned(d.carga)) > 0;
    if (f && fclose(f) != 0) bien = false;
    if (!bien) { estadoHistorial = H_SIN_ESCRIBIR; return; }
    anotar({ dia, float(d.saludExacta), int(d.carga) });
}

static int nivelPctSalud(float s) { s = std::round(s); return s >= 80 ? 0 : s >= 60 ? 1 : 2; }
static void escribirPct(char *t, size_t n, float v, bool signo) {  // sin decimal si es ,0
    v = std::round(v * 10) / 10;
    if (v == 0) v = 0;  // evita "-0"
    bool entero = v == std::round(v);
    fmt(t, n, signo && v > 0 ? "+%.*f" : "%.*f", entero ? 0 : 1, v);
}
static void escribirFecha(char *t, size_t n, int dia) {
    int a, m, d;
    fechaDesdeDia(dia, a, m, d);
    if (ingles) fmt(t, n, "%04d-%02d-%02d", a, m, d);  // dia/mes se confunde con mes/dia
    else fmt(t, n, "%02d/%02d/%02d", d, m, a % 100);
}
static void tarjetaDato(float x, const char *nombre, const char *valor, const char *pie, SDL_Color c, SDL_Color cValor) {
    relleno(x, 74, 180, 66, 12, FONDO);
    borde(x, 74, 180, 66, 12, c);
    texto(peq, nombre, x + 14, 92, GRIS);
    texto(titulo, valor, x + 14, 114, cValor, false, 154);
    texto(peq, pie, x + 14, 131, GRIS, false, 154);
}
static const char *PERIODOS[] = {"30 días", "1 año", "Todo"};
static void dibujarHistorial() {
    relleno(40, 10, 600, 420, 14, TARJETA);
    borde(40, 10, 600, 420, 14, BORDE);
    texto(titulo, "Historial de batería", 70, 48, BLANCO);
    for (int i = 0; i < 3; i++) {  // periodos
        float x = 392 + i * 78;
        relleno(x, 30, 72, 26, 13, i == periodo ? mezcla(VERDE) : FONDO);
        borde(x, 30, 72, 26, 13, i == periodo ? VERDE : BORDE);
        texto(peq, PERIODOS[i], x + 36, 47.5f, i == periodo ? BLANCO : GRIS, true, 62);
    }
    // Tramo de dias que se ve
    int fin = nRegistros ? registros[nRegistros-1].dia : 0, dia = hoy();
    if (dia > fin && periodo < 2) fin = dia;
    int ini = periodo == 0 ? fin - 29 : periodo == 1 ? fin - 364 : nRegistros ? registros[0].dia : 0;
    if (fin - ini < 6) ini = fin - 6;
    int desde = 0;
    while (desde < nRegistros && registros[desde].dia < ini) desde++;
    int n = nRegistros - desde;

    char v[32], p[48], f[16];
    if (nRegistros) {
        const Registro &u = registros[nRegistros-1];
        int nivelU = nivelPctSalud(u.salud);
        escribirPct(v, sizeof v - 2, u.salud, false);
        fmt(p, sizeof p, "%s %%", v);
        escribirFecha(f, sizeof f, u.dia);
        tarjetaDato(60, "Último registro", p, f, colorNivel(nivelU, VERDE), BLANCO);
    } else tarjetaDato(60, "Último registro", "Sin datos", "Aún no hay ninguno", BORDE, GRIS);
    if (n >= 2) {
        float cambio = std::round(registros[nRegistros-1].salud * 10) / 10 - std::round(registros[desde].salud * 10) / 10;
        escribirPct(v, sizeof v, cambio, true);
        fmt(p, sizeof p, "%s puntos", v);
        char pie[32];
        escribirFecha(f, sizeof f, registros[desde].dia);
        fmt(pie, sizeof pie, "desde el %s", f);
        tarjetaDato(250, "Cambio", p, pie, BORDE, BLANCO);
    } else tarjetaDato(250, "Cambio", "Sin datos", "Hacen falta dos días", BORDE, GRIS);
    fmt(p, sizeof p, n == 1 ? "%d día" : "%d días", n);
    tarjetaDato(440, "Registrados", p, "en este periodo", BORDE, n ? BLANCO : GRIS);

    // Grafica
    const float X0 = 104, X1 = 604, Y0 = 166, Y1 = 330;
    relleno(60, 150, 560, 206, 12, FONDO);
    borde(60, 150, 560, 206, 12, BORDE);
    float menor = 100, mayor = 100;
    for (int i = desde; i < nRegistros; i++) { menor = SDL_min(menor, registros[i].salud); mayor = SDL_max(mayor, registros[i].salud); }
    float bajo = SDL_clamp(std::floor((menor - 2) / 10) * 10, 0.0f, 70.0f), alto = std::ceil(mayor / 10) * 10;
    auto GY = [&](float s) { return Y1 - (s - bajo) / (alto - bajo) * (Y1 - Y0); };
    auto GX = [&](float d) { return X0 + (d - ini) / float(fin - ini) * (X1 - X0); };
    // Zonas bien, regular y mal, muy apagadas
    auto zona = [&](float a, float b, SDL_Color c) {
        a = SDL_max(a, bajo); b = SDL_min(b, alto);
        if (b > a) relleno(X0, GY(b), X1 - X0, GY(a) - GY(b), 0, entre(FONDO, c, 0.09f));
    };
    zona(80, 200, VERDE); zona(60, 80, AMBAR); zona(0, 60, ROJO);
    int paso = alto - bajo > 50 ? 20 : 10;
    for (int s = int(alto); s >= int(bajo); s -= paso) {
        linea(X0, GY(s), X1, GY(s), BORDE);
        fmt(v, sizeof v, "%d %%", s);
        textoDerecha(peq, v, X0 - 7, GY(s) + 4, GRIS);
    }
    if (nRegistros) for (int i = 0; i < 3; i++) {
        escribirFecha(f, sizeof f, ini + (fin - ini) * i / 2);
        if (i == 0) texto(peq, f, X0, 348, GRIS);
        else if (i == 1) texto(peq, f, (X0 + X1) / 2, 348, GRIS, true);
        else textoDerecha(peq, f, X1, 348, GRIS);
    }
    // Con muchos dias se agrupan, para dibujar como mucho 100 puntos
    const int GRUPOS = 100;
    int largo = fin - ini + 1, ancho = (largo + GRUPOS - 1) / GRUPOS;
    float ax = 0, ay = 0;
    int puntos = 0;
    SDL_Color ac = VERDE;
    for (int vuelta = 0; vuelta < 2; vuelta++) {  // primero la linea y encima los puntos
        puntos = 0;
        for (int i = desde; i < nRegistros; ) {
            int g = (registros[i].dia - ini) / ancho, m = 0;
            float sd = 0, ss = 0;
            for (; i < nRegistros && (registros[i].dia - ini) / ancho == g; i++, m++) { sd += registros[i].dia - ini; ss += registros[i].salud; }
            float gx = GX(ini + sd / m), gy = GY(ss / m);
            SDL_Color c = colorNivel(nivelPctSalud(ss / m), VERDE);
            if (vuelta == 0 && puntos) linea(ax, ay, gx, gy, c);
            if (vuelta == 1 && largo <= 31) disco(gx, gy, 3, c);
            ax = gx; ay = gy; ac = c; puntos++;
        }
    }
    if (puntos) {  // el ultimo late, como el marco de la pieza elegida
        disco(ax, ay, 7 + 1.5f * SDL_sinf(segundos() * 4), mezcla(ac));
        aro(ax, ay, 4, 1.2f, BLANCO, ac);
    }
    // Aviso de abajo
    const char *aviso = "Se apunta una vez al día, al abrir ToolNx. Se guarda en la microSD.";
    SDL_Color c = GRIS;
    if (estadoHistorial == H_SIN_FECHA) { aviso = "Pon la fecha de la consola para poder guardar el historial."; c = AMBAR; }
    else if (estadoHistorial == H_SIN_LECTURA) { aviso = "Hoy no se ha podido leer el chip de la batería."; c = AMBAR; }
    else if (estadoHistorial == H_SIN_ESCRIBIR) { aviso = "No se ha podido guardar en la microSD. Mira si está llena o protegida."; c = AMBAR; }
    else if (nRegistros < 2) aviso = "Vuelve a abrir ToolNx otro día y empezarás a ver la evolución.";
    texto(peq, aviso, 340, 382, c, true, 560);
    texto(peq, "Izquierda / derecha: periodo     B: volver", 340, 414, GRIS, true);
}

// ---------- Ventanas de las piezas (A o doble toque) ----------
static const char *ESTADOS_TXT[] = {"bien", "regular", "mal"};
static void etiqueta(float x, float y, int nivel, SDL_Color c) {
    if (nivel < 0) return;
    relleno(x, y, 66, 20, 10, mezcla(c));
    texto(peq, ESTADOS_TXT[nivel], x + 33, y + 14.5f, c, true, 60);
}
static void ventana(const char *nombre, SDL_Color c) {
    relleno(40, 10, 600, 420, 14, TARJETA);
    borde(40, 10, 600, 420, 14, c);
    texto(titulo, nombre, 70, 46, BLANCO);
    textoDerecha(peq, modeloTxt, 610, 45, GRIS);
}
static void explicacion(const char *a, const char *b, const char *c, bool fallo) {
    texto(peq, a, 60, 306, BLANCO, false, 560);
    texto(peq, b, 60, 326, GRIS, false, 560);
    texto(peq, fallo ? "El motivo del fallo y qué hacer están en Menú > Fallos." : c, 60, 346, GRIS, false, 560);
    texto(peq, "Bien, regular y mal son valores orientativos, no cifras oficiales de Nintendo.", 60, 366, GRIS, false, 560);
    texto(peq, "A / B: cerrar", 340, 414, GRIS, true);
}
// Casilla pequeña. Si la lectura falla, sale en gris con su codigo
static void casilla(float x, const char *nombre, const Lectura &l, const char *valor, const char *pie, SDL_Color cv = BLANCO) {
    char c[24], p[40];
    relleno(x, 212, 132, 66, 12, FONDO);
    borde(x, 212, 132, 66, 12, BORDE);
    texto(peq, nombre, x + 12, 230, GRIS, false, 110);
    if (!l.ok) {
        codigo(c, sizeof c, l.rc);
        fmt(p, sizeof p, strchr(c, '-') ? "Código %s" : "Dio un %s", tr(c));
        valor = "Sin lectura"; pie = p;
    }
    texto(titulo, valor, x + 12, 252, l.ok ? cv : GRIS, false, 110);
    if (*pie) texto(peq, pie, x + 12, 269, GRIS, false, 110);
}
static const float CASILLAS[] = {60, 202.7f, 345.3f, 488};
// Trozo de aro, de a a b en grados (0 a la derecha, 90 arriba), en el sentido de las agujas del reloj
static void arco(float cx, float cy, float r, float grosor, float desde, float hasta, SDL_Color c) {
    int n = int((desde - hasta) / 5) + 1;
    for (int i = 0; i < n; i++) {
        float a = (desde + (hasta - desde) * i / n) * float(M_PI) / 180, b = (desde + (hasta - desde) * (i + 1) / n) * float(M_PI) / 180;
        for (float k = r - grosor; k <= r; k += 1)
            linea(cx + k*SDL_cosf(a), cy - k*SDL_sinf(a), cx + k*SDL_cosf(b), cy - k*SDL_sinf(b), c);
    }
}

// Temperaturas de los ultimos 5 minutos, solo mientras ToolNx esta abierta
struct MuestraTemp { u32 t; float soc, placa; bool socOk, placaOk; };
static const int MAX_TEMP = 300;
static MuestraTemp temps[MAX_TEMP];
static int nTemps = 0, sigTemp = 0;
static bool hayExtremos = false;
static float socMin = 0, socMax = 0;
static void anotarTemp(const Datos &d) {
    temps[sigTemp] = { SDL_GetTicks(), d.soc, d.placa, d.soc_l.ok, d.placa_l.ok };
    sigTemp = (sigTemp + 1) % MAX_TEMP;
    if (nTemps < MAX_TEMP) nTemps++;
    if (!d.soc_l.ok) return;
    socMin = hayExtremos ? SDL_min(socMin, d.soc) : d.soc;
    socMax = hayExtremos ? SDL_max(socMax, d.soc) : d.soc;
    hayExtremos = true;
}
static void dibujarTemperatura(const Datos &d) {
    int n = nivelSoc(d);
    SDL_Color c = colorNivel(n, AZUL);
    ventana("Temperatura", c);
    char v[48];
    // Medidor de 20 a 100 grados
    relleno(60, 62, 200, 138, 12, FONDO);
    borde(60, 62, 200, 138, 12, c);
    texto(peq, "SoC", 74, 82, GRIS);
    etiqueta(186, 68, n, c);
    auto G = [](float t) { return 180 - (SDL_clamp(t, 20.0f, 100.0f) - 20) / 80 * 180; };
    arco(160, 168, 62, 7, 180, G(60) + 1, mezcla(AZUL));
    arco(160, 168, 62, 7, G(60) - 1, G(75) + 1, mezcla(AMBAR));
    arco(160, 168, 62, 7, G(75) - 1, 0, mezcla(ROJO));
    if (n >= 0) {
        if (d.soc > 21) arco(160, 168, 62, 7, 180, G(d.soc), c);
        float a = G(d.soc) * float(M_PI) / 180;
        aro(160 + 58.5f*SDL_cosf(a), 168 - 58.5f*SDL_sinf(a), 6, 1.5f, BLANCO, c);
        escribirGrados(v, sizeof v, d.soc, 0);
        texto(grande, v, 160, 168, BLANCO, true, 96);
    } else texto(peq, "Sin lectura", 160, 164, GRIS, true, 96);
    texto(peq, fahrenheit ? "68" : "20", 101, 188, GRIS, true);
    texto(peq, fahrenheit ? "212" : "100", 219, 188, GRIS, true);
    // Grafica
    const float X0 = 312, X1 = 608, Y0 = 92, Y1 = 176;
    relleno(272, 62, 348, 138, 12, FONDO);
    borde(272, 62, 348, 138, 12, BORDE);
    texto(peq, "Últimos 5 minutos", 286, 82, GRIS);
    disco(480, 78, 3, AZUL); texto(peq, "SoC", 487, 82, GRIS);
    disco(534, 78, 3, GRIS); texto(peq, "Placa", 541, 82, GRIS);
    float alto = 90;
    for (int i = 0; i < nTemps; i++) if (temps[i].socOk && temps[i].soc > 88) alto = 120;
    auto GY = [&](float t) { return Y1 - (SDL_clamp(t, 20.0f, alto) - 20) / (alto - 20) * (Y1 - Y0); };
    relleno(X0, GY(60), X1 - X0, Y1 - GY(60), 0, entre(FONDO, AZUL, 0.09f));
    relleno(X0, GY(75), X1 - X0, GY(60) - GY(75), 0, entre(FONDO, AMBAR, 0.09f));
    relleno(X0, GY(alto), X1 - X0, GY(75) - GY(alto), 0, entre(FONDO, ROJO, 0.09f));
    static const int MARCAS[] = {20, 60, 75};
    for (int m : MARCAS) {
        linea(X0, GY(m), X1, GY(m), BORDE);
        fmt(v, sizeof v, "%.0f", grados(m));
        textoDerecha(peq, v, X0 - 6, GY(m) + 4, GRIS);
    }
    texto(peq, "hace 5 min", X0, 192, GRIS);
    textoDerecha(peq, "ahora", X1, 192, GRIS);
    u32 ahora = SDL_GetTicks();
    for (int linea_ = 0; linea_ < 2; linea_++) {  // primero la placa y encima el SoC
        bool hay = false;
        float ax = 0, ay = 0;
        u32 at = 0;
        for (int i = 0; i < nTemps; i++) {
            const MuestraTemp &m = temps[(sigTemp - nTemps + i + MAX_TEMP) % MAX_TEMP];
            float edad = (ahora - m.t) / 1000.0f, t = linea_ ? m.soc : m.placa;
            if (edad > 300) continue;
            if (!(linea_ ? m.socOk : m.placaOk)) { hay = false; continue; }
            float x = X1 - edad / 300 * (X1 - X0), y = GY(t);
            if (hay && m.t - at < 4000) linea(ax, ay, x, y, linea_ ? c : GRIS);  // si falta un rato, no se une
            ax = x; ay = y; at = m.t; hay = true;
        }
        if (linea_ && hay && n >= 0) aro(ax, ay, 4, 1.2f, BLANCO, c);
    }
    // Casillas
    escribirGrados(v, sizeof v, d.placa, 0);
    casilla(CASILLAS[0], "Placa", d.placa_l, v, "sensor de la placa");
    const Lectura ext = hayExtremos ? Lectura{0, true} : d.soc_l;
    escribirGrados(v, sizeof v, socMax, 0);
    casilla(CASILLAS[1], "Máxima", ext, v, "desde que abriste");
    escribirGrados(v, sizeof v, socMin, 0);
    casilla(CASILLAS[2], "Mínima", ext, v, "desde que abriste");
    fmt(v, sizeof v, d.ventilador ? "%d %%" : "Parado", d.ventilador);
    casilla(CASILLAS[3], "Ventilador", d.vent_l, v, "nivel, no rpm");
    explicacion("El SoC es el chip principal: procesador y gráfica. Es normal que se caliente al jugar.",
                fahrenheit ? "Bien: menos de 140 °F     Regular: de 140 a 165 °F     Mal: 167 °F o más"
                    : "Bien: menos de 60 °C     Regular: de 60 a 74 °C     Mal: 75 °C o más",
                fahrenheit ? "Si pasa de 167 °F a menudo, revisa el ventilador y la pasta térmica."
                    : "Si pasa de 75 °C a menudo, revisa el ventilador y la pasta térmica.", n < 0);
}

// Datos de las memorias que da la consola. Se leen al abrir su ventana y no se escribe nada en ellas
struct Memorias {
    Lectura emu_l, vida_l, modoSd_l, real_l;
    bool emuMMC = false;
    int vidaA = 0, vidaB = 0, reserva = 0;  // registro de la eMMC: de 10 en 10 %, como lo guarda ella
    s64 modoSd = 0, real = 0;
};
static Memorias mem;
static void leerMemorias(int cual) {
    mem = Memorias();
    u64 emu = 0;
    Result rc = splInitialize();
    if (R_SUCCEEDED(rc)) { rc = splGetConfig((SplConfigItem)65007, &emu); splExit(); }  // emuMMC de Atmosphere
    mem.emu_l = res(rc);
    mem.emuMMC = emu != 0;
    FsDeviceOperator op;
    rc = fsOpenDeviceOperator(&op);
    mem.vida_l = mem.modoSd_l = mem.real_l = res(rc);
    if (R_FAILED(rc)) return;
    if (cual == 1) {
        // Una microSD no tiene este registro, asi que siempre es el de la memoria real, tambien en emuMMC.
        // Para asegurarse, el tamaño que declara tiene que ser el de una memoria de Switch (32 o 64 GB)
        static u8 csd[0x200];
        memset(csd, 0, sizeof csd);
        rc = fsDeviceOperatorGetMmcExtendedCsd(&op, csd, sizeof csd, sizeof csd);
        mem.reserva = csd[267]; mem.vidaA = csd[268]; mem.vidaB = csd[269];
        // 192 es la version del registro: el desgaste existe desde la 7
        u32 sectores = 0;
        memcpy(&sectores, csd + 212, 4);
        s64 tam = s64(sectores) * 512;
        bool esSwitch = (tam > 29 * s64(GB) && tam < 32 * s64(GB)) || (tam > 57 * s64(GB) && tam < 64 * s64(GB));
        mem.vida_l = resRango(rc, esSwitch && csd[192] >= 7 && csd[192] <= 10 && mem.vidaA <= 11 && mem.vidaB <= 11 && mem.reserva <= 3);
    }
    if (cual == 3) {
        mem.modoSd_l = res(fsDeviceOperatorGetSdCardSpeedMode(&op, &mem.modoSd));
        mem.real_l = res(fsDeviceOperatorGetSdCardUserAreaSize(&op, &mem.real));
    }
    fsDeviceOperatorClose(&op);
}
static SDL_Color textoVida(char *t, size_t n, int v) {  // 1: hasta el 10 % gastado ... 11: ha pasado su vida prevista
    if (v == 0) fmt(t, n, "No lo da");
    else if (v == 11) fmt(t, n, "Superado");
    else fmt(t, n, "%d a %d %%", (v - 1) * 10, v * 10);
    return v == 0 ? GRIS : v <= 7 ? BLANCO : v <= 9 ? AMBAR : ROJO;
}
static void dibujarMemoria(const Datos &d, bool sd) {
    const Disco &k = sd ? d.sd : d.interna;
    int n = nivelEspacio(k);
    SDL_Color c = colorNivel(n, VERDE);
    ventana(sd ? "microSD" : "Memoria interna", c);
    char v[64], t[64];
    // Aro con lo ocupado
    relleno(60, 62, 200, 138, 12, FONDO);
    borde(60, 62, 200, 138, 12, BORDE);
    float usado = n >= 0 ? 1 - float(double(k.libre) / k.total) : 0;
    arco(160, 131, 56, 9, 90, -270, BORDE);
    if (usado > 0.005f) arco(160, 131, 56, 9, 90, 90 - 360 * usado, c);
    if (n >= 0) {
        fmt(v, sizeof v, "%.0f %%", 100 - pctLibre(k));
        texto(grande, v, 160, 136, BLANCO, true, 84);
        texto(peq, "ocupado", 160, 154, GRIS, true);
    } else texto(peq, "Sin datos", 160, 135, GRIS, true);
    // Espacio
    relleno(272, 62, 348, 138, 12, FONDO);
    borde(272, 62, 348, 138, 12, c);
    texto(peq, "Espacio libre", 286, 82, GRIS);
    etiqueta(540, 68, n, c);
    if (n >= 0) {
        fmt(v, sizeof v, "%.1f GB", k.libre / GB);
        texto(grande, v, 286, 118, BLANCO, false, 200);
        fmt(t, sizeof t, "%.0f %% del total", pctLibre(k));
        textoDerecha(peq, t, 606, 118, GRIS);
        // Lo ocupado, sobre los limites de regular (85 %) y mal (95 %)
        const float X = 286, A = 320;
        relleno(X, 132, A*0.85f - 1, 8, 2, mezcla(VERDE));
        relleno(X + A*0.85f, 132, A*0.10f - 1, 8, 2, mezcla(AMBAR));
        relleno(X + A*0.95f, 132, A*0.05f, 8, 2, mezcla(ROJO));
        relleno(X, 132, A * SDL_clamp(usado, 0.0f, 1.0f), 8, 2, c);
        fmt(t, sizeof t, "Ocupado: %.1f GB", (k.total - k.libre) / GB);
        texto(peq, t, 286, 164, BLANCO);
        fmt(t, sizeof t, "Total: %.1f GB", k.total / GB);
        textoDerecha(peq, t, 606, 164, BLANCO);
        texto(peq, !sd && mem.emu_l.ok && mem.emuMMC ? "Es la memoria de la emuMMC, no la de la consola." : "Según el sistema de la consola.", 286, 186, GRIS, false, 320);
    } else {
        char q[24];
        codigo(q, sizeof q, k.l.rc);
        if (k.l.ok) fmt(t, sizeof t, "El sistema no dio el tamaño");
        else fmt(t, sizeof t, strchr(q, '-') ? "Código %s" : "Dio un %s", tr(q));
        texto(grande, "Sin lectura", 286, 126, GRIS);
        texto(peq, t, 286, 152, GRIS);
    }
    const Lectura si = {0, true};
    if (sd) {
        // Modo en el que la consola habla con la tarjeta y su tope teorico; no es una prueba de velocidad
        static const struct { const char *nombre, *tope; } MODOS[] = { {"Sin iniciar", ""}, {"Normal", "tope 12.5 MB/s"},
            {"High Speed", "tope 25 MB/s"}, {"SDR12", "tope 12.5 MB/s"}, {"SDR25", "tope 25 MB/s"}, {"SDR50", "tope 50 MB/s"},
            {"SDR104", "tope 104 MB/s"}, {"DDR50", "tope 50 MB/s"} };
        bool conocido = mem.modoSd >= 0 && mem.modoSd < 8;
        casilla(CASILLAS[0], "Modo de conexión", mem.modoSd_l, conocido ? MODOS[mem.modoSd].nombre : "Desconocido", conocido ? MODOS[mem.modoSd].tope : "");
        // La tarjeta entera no puede ser menor que su particion
        Lectura real = mem.real_l;
        if (real.ok && (mem.real <= 0 || (n >= 0 && mem.real < k.total))) real = res(RC_IMPOSIBLE);
        fmt(v, sizeof v, "%.1f GB", mem.real / GB);
        casilla(CASILLAS[1], "Tarjeta entera", real, v, "tamaño real");
        fmt(v, sizeof v, "%.1f GB", (mem.real - k.total) / GB);
        if (n >= 0) casilla(CASILLAS[2], "Otras partes", real, v, "fuera de este total");
        else casilla(CASILLAS[2], "Otras partes", si, "Sin datos", "", GRIS);
        casilla(CASILLAS[3], "Desgaste", si, "No se sabe", "no hay dato", GRIS);
        explicacion("Aquí se guardan juegos, capturas y homebrew. Se mide el espacio, no el desgaste.",
                    "Libre:  Bien: 15 % o más     Regular: menos del 15 %     Mal: menos del 5 %",
                    "Para saber si tiene errores, usa Menú > Banco de pruebas > microSD.", n < 0);
        return;
    }
    const Lectura &l = mem.vida_l;
    const char *pie = mem.emuMMC ? "memoria real" : "de su vida útil";
    SDL_Color cv = textoVida(v, sizeof v, mem.vidaA);
    casilla(CASILLAS[0], "Desgaste A", l, v, pie, cv);
    cv = textoVida(v, sizeof v, mem.vidaB);
    casilla(CASILLAS[1], "Desgaste B", l, v, pie, cv);
    static const char *R[] = {"No lo da", "Normal", "Aviso", "Urgente"};
    const SDL_Color CR[] = {GRIS, BLANCO, AMBAR, ROJO};
    casilla(CASILLAS[2], "Reserva", l, R[mem.reserva & 3], mem.emuMMC ? "memoria real" : "bloques de repuesto", CR[mem.reserva & 3]);
    casilla(CASILLAS[3], "Sistema", mem.emu_l, mem.emuMMC ? "emuMMC" : "sysMMC", mem.emuMMC ? "en la microSD" : "memoria real");
    explicacion("Guarda el sistema, partidas y juegos. El desgaste lo apunta la propia memoria, de 10 en 10 %.",
                "Libre:  Bien: 15 % o más     Regular: menos del 15 %     Mal: menos del 5 %",
                "Con poco espacio pueden fallar descargas y actualizaciones.", n < 0);
}
static void dibujarBateria(const Datos &d) {
    int n = nivelSalud(d);
    SDL_Color c = colorNivel(n, VERDE);
    ventana("Batería", c);
    char v[64], t[64];
    // Se mueve corriente si pasa de 20 mA; por debajo es el ruido normal de la medida
    // La corriente es una media de unos segundos: al desenchufar puede tardar un poco en ponerse en negativo,
    // asi que nunca se dice "cargando" sin un cargador conectado
    bool conectado = d.carg_l.ok && d.cargador != PsmChargerType_Unconnected;
    bool cargando = conectado && d.corriente_l.ok && d.corriente > 20, gastando = d.corriente_l.ok && d.corriente < -20;
    bool ajustando = d.carg_l.ok && !conectado && d.corriente_l.ok && d.corriente > 20;

    // Izquierda: la carga, dentro de una bateria dibujada
    relleno(60, 62, 274, 138, 12, FONDO);
    borde(60, 62, 274, 138, 12, BORDE);
    texto(peq, "Carga", 74, 82, GRIS);
    textoDerecha(peq, cargando ? "cargando" : conectado ? "enchufada" : d.carg_l.ok ? "sin cargador" : "", 320, 82, cargando ? VERDE : GRIS);
    SDL_Color cc = !d.carga_l.ok ? GRIS : d.carga > 20 ? VERDE : d.carga > 10 ? AMBAR : ROJO;
    relleno(78, 94, 226, 66, 10, TARJETA);
    relleno(306, 114, 8, 26, 3, d.carga_l.ok ? cc : BORDE);
    if (d.carga_l.ok) {
        float ancho = 218 * SDL_min(d.carga, 100u) / 100.0f;
        relleno(82, 98, ancho, 58, 7, mezcla(cc));
        if (cargando && ancho > 24) {  // un brillo que avanza mientras carga
            float u = SDL_fmodf(segundos() * 0.5f, 1.0f);
            relleno(82 + u * (ancho - 14), 98, 14, 58, 7, entre(mezcla(cc), cc, 0.35f * SDL_sinf(u * float(M_PI))));
        }
    }
    borde(78, 94, 226, 66, 10, cc);
    if (d.carga_l.ok) fmt(v, sizeof v, "%u %%", unsigned(d.carga));
    else fmt(v, sizeof v, "Sin lectura");
    texto(grande, v, 191, 138, d.carga_l.ok ? BLANCO : GRIS, true, 200);
    if (d.chip_l.ok) fmt(t, sizeof t, "Según el chip: %.0f mAh, %.1f %%", d.mahAhora, 100 * d.mahAhora / d.mahLleno);
    else fmt(t, sizeof t, "Sin lectura del chip");
    texto(peq, t, 78, 184, GRIS, false, 236);

    // Derecha: la salud
    relleno(346, 62, 274, 138, 12, FONDO);
    borde(346, 62, 274, 138, 12, c);
    texto(peq, "Salud", 360, 82, GRIS);
    if (n >= 0) {
        etiqueta(540, 68, n, c);
        fmt(v, sizeof v, "%.0f %%", d.salud);
        texto(grande, v, 360, 116, BLANCO);
        // Las zonas apagadas son los limites
        relleno(360, 128, 246*0.6f - 1, 5, 1, mezcla(ROJO));
        relleno(360 + 246*0.6f, 128, 246*0.2f - 1, 5, 1, mezcla(AMBAR));
        relleno(360 + 246*0.8f, 128, 246*0.2f, 5, 1, mezcla(VERDE));
        relleno(360, 128, 246 * SDL_clamp(float(d.salud) / 100, 0.0f, 1.0f), 5, 1, c);
    } else {
        char k[24];
        codigo(k, sizeof k, d.salud_l.rc);
        fmt(t, sizeof t, strchr(k, '-') ? "Código %s" : "Dio un %s", tr(k));
        texto(grande, "Sin lectura", 360, 116, GRIS, false, 246);
        texto(peq, t, 360, 136, GRIS);
    }
    if (d.saludChip) {
        fmt(t, sizeof t, "Llena: %.0f de %.0f mAh", d.mahLleno, d.mahFabrica);
        texto(peq, t, 360, 160, BLANCO, false, 246);
        char q[16];
        escribirPct(q, sizeof q, d.saludExacta, false);
        fmt(t, sizeof t, "Exacta: %s %%", q);
        texto(peq, t, 360, 184, GRIS, false, 246);
    } else texto(peq, d.salud_l.ok ? "Según el sistema: sin lectura del chip" : "Capacidad: sin lectura del chip", 360, 172, GRIS, false, 246);

    // Abajo: cuatro casillas
    escribirGrados(v, sizeof v, d.tempBat, 1);
    casilla(CASILLAS[0], "Temperatura", d.temp_l, v, "de la batería");
    fmt(v, sizeof v, "%.2f V", d.voltaje);
    casilla(CASILLAS[1], "Voltaje", d.volt_l, v, "de la batería");
    fmt(v, sizeof v, "%+.0f mA", std::round(d.corriente) == 0 ? 0.0f : d.corriente);
    t[0] = 0;
    if (d.volt_l.ok) fmt(t, sizeof t, "%s %.1f W", tr(cargando ? "entran" : gastando ? "salen" : ""), SDL_fabsf(d.corriente) * d.voltaje / 1000);
    casilla(CASILLAS[2], "Corriente", d.corriente_l, v, cargando || gastando ? t : ajustando ? "actualizando..." : "casi nada");
    // Lo que contesta la consola sobre el cargador, sin añadir nada
    casilla(CASILLAS[3], "Cargador", d.carg_l, conectado ? "Conectado" : "No", !conectado ? "sin enchufar"
        : d.cargador == PsmChargerType_EnoughPower ? "potencia completa"
        : d.cargador == PsmChargerType_LowPower ? "poca potencia" : "no compatible del todo");

    explicacion("La salud es la capacidad que conserva comparada con cuando era nueva.",
                "Bien: 80 % o más     Regular: de 60 a 79 %     Mal: menos del 60 %",
                "Por debajo del 60 % durará bastante menos: plantéate cambiarla.", n < 0);
}
static void dibujarInfo(const Datos &d, int i) {
    oscurecer();
    if (i == 0) dibujarTemperatura(d);
    else if (i == 2) dibujarBateria(d);
    else dibujarMemoria(d, i == 3);
}

// ---------- Test de microSD ----------
// Escribe un archivo temporal con datos que cambian en cada prueba, lo lee entero y compara byte a byte.
// Despues hace lecturas pequeñas salteadas. Siempre borra el archivo: al acabar, al cancelar, al salir
// y, por si hubo un corte, al abrir ToolNx. No toca ningun otro archivo.
#ifndef TEST_TAMANOS
#define TEST_TAMANOS {256, 1024, 2048}
#endif
static const int TEST_MB[] = TEST_TAMANOS;
static const u64 TROZO = 4 * 1024 * 1024;
static const int MAX_TROZOS = 512, PEQUENAS = 1024, PEQ_POR_VEZ = 32;
enum { T_LISTO, T_ESCRIBIR, T_LEER, T_PEQUENAS, T_FIN, T_FALLO, T_CANCELADO };
enum { TF_LECTURA, TF_ESPACIO, TF_BATERIA, TF_MEMORIA };
struct Test {
    int paso = T_LISTO, trozos = 0, n = 0, pasoFallo = 0, motivo = TF_LECTURA;
    u64 semilla = 0;
    u32 trozoEsc[MAX_TROZOS] = {}, trozoLec[MAX_TROZOS] = {};  // microsegundos de cada trozo
    u64 usEsc = 0, usLec = 0, usPeq = 0;
    u64 bytesMal = 0;
    Result rc = 0;
};
static Test test;
static Test ultimoTest;        // el ultimo terminado, para el informe
static bool hayTest = false;
static int tamTest = 1;          // indice en TEST_MB; se recuerda entre pruebas
static FsFile archivoTest;
static bool archivoAbierto = false;
static u8 *bufDatos = nullptr, *bufLeido = nullptr;
static const char *rutaTest() {  // el sistema pide un bloque de memoria de FS_MAX_PATH, no solo el texto
    static char r[FS_MAX_PATH] = "/switch/ToolNx/test_microsd.tmp";
    return r;
}
static bool testEnMarcha() { return test.paso >= T_ESCRIBIR && test.paso <= T_PEQUENAS; }
static u64 microsegundos() { return armTicksToNs(armGetSystemTick()) / 1000; }
static void limpiarTest() {
    if (archivoAbierto) { fsFileClose(&archivoTest); archivoAbierto = false; }
    FsFileSystem *fs = fsdevGetDeviceFileSystem("sdmc");
    if (fs) fsFsDeleteFile(fs, rutaTest());  // si no existe, no pasa nada
    free(bufDatos); free(bufLeido);
    bufDatos = bufLeido = nullptr;
}
static void terminarTest(int paso) {
    limpiarTest();
    appletSetAutoSleepDisabled(false);
    test.pasoFallo = test.paso;
    test.paso = paso;
    if (paso == T_FIN || (paso == T_FALLO && test.motivo == TF_LECTURA)) { ultimoTest = test; hayTest = true; }
}
static void falloTest(int motivo, Result rc) {
    test.motivo = motivo;
    test.rc = rc;
    terminarTest(T_FALLO);
}
static void cancelarTest() { if (testEnMarcha()) terminarTest(T_CANCELADO); }
// Datos de un trozo: dependen de la prueba y de su posicion, asi se nota si la tarjeta devuelve otro sitio
static void generarTrozo(u8 *b, int trozo) {
    u64 x = (test.semilla ^ (u64(trozo + 1) * 0x9E3779B97F4A7C15ULL)) | 1;
    u64 *p = (u64 *)b;
    for (size_t i = 0; i < TROZO / 8; i++) { x ^= x << 13; x ^= x >> 7; x ^= x << 17; p[i] = x; }
}
static void empezarTest(const Datos &d) {
    test = Test();
    s64 tam = s64(TEST_MB[tamTest]) * 1024 * 1024;
    test.trozos = int(tam / s64(TROZO));
    test.paso = T_ESCRIBIR;
    bool conectado = d.carg_l.ok && d.cargador != PsmChargerType_Unconnected;
    if (d.carga_l.ok && d.carga < 15 && !conectado) { falloTest(TF_BATERIA, 0); return; }
    // Se deja siempre 1 GB libre de margen
    Disco k = leerDisco(NcmStorageId_SdCard, d.sd.l.ok ? 0 : d.sd.l.rc);
    if (!k.l.ok) { falloTest(TF_LECTURA, k.l.rc); return; }
    if (k.libre < tam + s64(GB)) { falloTest(TF_ESPACIO, 0); return; }
    bufDatos = (u8 *)aligned_alloc(0x1000, TROZO);
    bufLeido = (u8 *)aligned_alloc(0x1000, TROZO);
    if (!bufDatos || !bufLeido) { falloTest(TF_MEMORIA, 0); return; }
    mkdir("sdmc:/switch", 0777);
    mkdir("sdmc:/switch/ToolNx", 0777);
    FsFileSystem *fs = fsdevGetDeviceFileSystem("sdmc");
    if (!fs) { falloTest(TF_LECTURA, MAKERESULT(Module_Libnx, LibnxError_NotFound)); return; }
    fsFsDeleteFile(fs, rutaTest());
    Result rc = fsFsCreateFile(fs, rutaTest(), tam, 0);
    if (R_SUCCEEDED(rc)) rc = fsFsOpenFile(fs, rutaTest(), FsOpenMode_Read | FsOpenMode_Write, &archivoTest);
    if (R_FAILED(rc)) { falloTest(TF_LECTURA, rc); return; }
    archivoAbierto = true;
    test.semilla = armGetSystemTick() * 0x2545F4914F6CDD1DULL;
    appletSetAutoSleepDisabled(true);  // que no se duerma a medias
}
// Un trozo por fotograma. Solo se cronometra la tarjeta, no preparar ni comparar los datos
static void avanzarTest() {
    Test &t = test;
    if (!testEnMarcha()) return;
    Result rc = 0;
    if (t.paso == T_ESCRIBIR) {
        generarTrozo(bufDatos, t.n);
        u64 a = microsegundos();
        rc = fsFileWrite(&archivoTest, s64(t.n) * TROZO, bufDatos, TROZO, FsWriteOption_None);
        if (R_SUCCEEDED(rc) && t.n == t.trozos - 1) rc = fsFileFlush(&archivoTest);
        u64 us = microsegundos() - a;
        if (R_FAILED(rc)) { falloTest(TF_LECTURA, rc); return; }
        t.trozoEsc[t.n] = u32(us); t.usEsc += us;
    } else if (t.paso == T_LEER) {
        u64 leido = 0, a = microsegundos();
        rc = fsFileRead(&archivoTest, s64(t.n) * TROZO, bufLeido, TROZO, FsReadOption_None, &leido);
        u64 us = microsegundos() - a;
        if (R_FAILED(rc)) { falloTest(TF_LECTURA, rc); return; }
        t.trozoLec[t.n] = u32(us); t.usLec += us;
        generarTrozo(bufDatos, t.n);
        if (leido != TROZO) t.bytesMal += TROZO - leido;
        if (memcmp(bufDatos, bufLeido, leido) != 0)
            for (u64 i = 0; i < leido; i++) t.bytesMal += bufDatos[i] != bufLeido[i];
    } else {
        for (int i = 0; i < PEQ_POR_VEZ; i++) {
            u64 x = t.semilla + u64(t.n * PEQ_POR_VEZ + i) * 0x9E3779B97F4A7C15ULL;
            x ^= x >> 31; x *= 0xBF58476D1CE4E5B9ULL; x ^= x >> 29;
            s64 pos = s64(x % (u64(t.trozos) * TROZO / 4096)) * 4096;
            u64 leido = 0, a = microsegundos();
            rc = fsFileRead(&archivoTest, pos, bufLeido, 4096, FsReadOption_None, &leido);
            t.usPeq += microsegundos() - a;
            if (R_FAILED(rc)) { falloTest(TF_LECTURA, rc); return; }
        }
    }
    if (++t.n < (t.paso == T_PEQUENAS ? PEQUENAS / PEQ_POR_VEZ : t.trozos)) return;
    t.n = 0;
    if (t.paso == T_PEQUENAS) terminarTest(T_FIN);
    else t.paso++;
}
static float mbs(u64 bytes, u64 us) { return us ? float(double(bytes) / us) : 0; }  // bytes por microsegundo = MB/s
static void dibujarTest() {
    const Test &t = test;
    bool marcha = testEnMarcha(), fin = t.paso == T_FIN, mal = t.bytesMal > 0;
    int hasta = marcha || fin ? t.paso : t.pasoFallo;  // paso al que se llego
    SDL_Color c = mal || t.paso == T_FALLO ? ROJO : fin ? VERDE : BORDE;
    relleno(40, 10, 600, 420, 14, TARJETA);
    borde(40, 10, 600, 420, 14, c);
    texto(titulo, "Test de microSD", 70, 48, BLANCO);
    char v[64], u[64];
    if (t.paso == T_LISTO) {
        for (int i = 0; i < 3; i++) {
            float x = 392 + i * 78;
            relleno(x, 30, 72, 26, 13, i == tamTest ? mezcla(VERDE) : FONDO);
            borde(x, 30, 72, 26, 13, i == tamTest ? VERDE : BORDE);
            fmt(v, sizeof v, TEST_MB[i] < 1024 ? "%d MB" : "%d GB", TEST_MB[i] < 1024 ? TEST_MB[i] : TEST_MB[i] / 1024);
            texto(peq, v, x + 36, 47.5f, i == tamTest ? BLANCO : GRIS, true, 62);
        }
    } else {
        static const char *NOMBRES[] = {"Escribir", "Comparar", "Pequeñas"};
        linea(430, 40, 580, 40, BORDE);
        int actual = marcha ? t.paso - T_ESCRIBIR : fin ? 3 : SDL_max(0, t.pasoFallo - T_ESCRIBIR);
        if (actual > 0) linea(430, 40, 430 + 75 * SDL_min(actual, 2), 40, VERDE);
        for (int i = 0; i < 3; i++) {
            float x = 430 + 75 * i;
            bool hecho = i < actual, este = marcha && i == actual;
            if (este) disco(x, 40, 13 + 1.5f * SDL_sinf(segundos() * 4), mezcla(VERDE));
            aro(x, 40, 10, 1.5f, hecho || este ? VERDE : BORDE, hecho ? mezcla(VERDE) : TARJETA);
            fmt(v, sizeof v, "%d", i + 1);
            texto(peq, v, x, 44.5f, hecho || este ? BLANCO : GRIS, true);
            texto(peq, NOMBRES[i], x, 67, este ? BLANCO : GRIS, true);
        }
    }
    // Aro de avance: cada paso cuenta segun lo que suele tardar
    relleno(60, 78, 200, 138, 12, FONDO);
    borde(60, 78, 200, 138, 12, BORDE);
    float av = t.trozos ? float(t.n) / t.trozos : 0, total = 0;
    if (hasta == T_ESCRIBIR) total = 0.55f * av;
    else if (hasta == T_LEER) total = 0.55f + 0.40f * av;
    else if (hasta == T_PEQUENAS) total = 0.95f + 0.05f * t.n / (PEQUENAS / PEQ_POR_VEZ);
    if (fin) total = 1;
    if (t.paso == T_LISTO) total = 0;
    arco(160, 147, 56, 9, 90, -270, BORDE);
    SDL_Color ca = mal || t.paso == T_FALLO ? ROJO : t.paso == T_CANCELADO ? GRIS : VERDE;
    if (total > 0.005f) arco(160, 147, 56, 9, 90, 90 - 360 * total, ca);
    fmt(v, sizeof v, "%.0f %%", std::floor(total * 100));
    texto(grande, v, 160, 152, BLANCO, true, 84);
    texto(peq, t.paso == T_LISTO ? "sin empezar" : marcha ? "en marcha" : fin ? "terminado" : t.paso == T_CANCELADO ? "cancelado" : "parado", 160, 170, GRIS, true, 90);
    // Velocidad de cada trozo
    const float X0 = 312, X1 = 608, Y0 = 108, Y1 = 192;
    relleno(272, 78, 348, 138, 12, FONDO);
    borde(272, 78, 348, 138, 12, BORDE);
    texto(peq, "Velocidad, MB/s", 286, 98, GRIS);
    disco(444, 94, 3, AZUL); texto(peq, "Escritura", 451, 98, GRIS);
    disco(534, 94, 3, VERDE); texto(peq, "Lectura", 541, 98, GRIS);
    const int GRUPOS = 100;
    int porGrupo = SDL_max(1, (t.trozos + GRUPOS - 1) / GRUPOS);
    float tope = 50;
    int hechos[2] = { hasta > T_ESCRIBIR ? t.trozos : t.n, hasta > T_LEER ? t.trozos : hasta == T_LEER ? t.n : 0 };
    auto grupo = [&](int q, int i) {
        u64 us = 0; int m = 0;
        for (int k = i; k < i + porGrupo && k < hechos[q]; k++, m++) us += q ? t.trozoLec[k] : t.trozoEsc[k];
        return mbs(m * TROZO, us);
    };
    for (int q = 0; q < 2; q++) for (int i = 0; i < hechos[q]; i += porGrupo) tope = SDL_max(tope, grupo(q, i));
    tope = std::ceil(tope / 25) * 25;
    for (int i = 0; i <= 2; i++) {
        float y = Y1 - i * (Y1 - Y0) / 2;
        linea(X0, y, X1, y, BORDE);
        fmt(v, sizeof v, "%.0f", tope * i / 2);
        textoDerecha(peq, v, X0 - 6, y + 4, GRIS);
    }
    for (int q = 0; q < 2; q++) {
        float ax = 0, ay = 0;
        for (int i = 0; i < hechos[q]; i += porGrupo) {
            float x = X0 + (X1 - X0) * i / SDL_max(1, t.trozos - porGrupo), y = Y1 - grupo(q, i) / tope * (Y1 - Y0);
            x = SDL_min(x, X1);
            if (i) linea(ax, ay, x, y, q ? VERDE : AZUL);
            ax = x; ay = y;
        }
    }
    fmt(v, sizeof v, "Archivo de prueba: %d MB", (t.trozos ? t.trozos * 4 : TEST_MB[tamTest]));
    texto(peq, v, X0, 208, GRIS);
    // Casillas: solo se enseña una media cuando su paso ha terminado
    const float Y = 16;  // van un poco mas abajo que en las otras ventanas
    auto cas = [&](int i, const char *nombre, bool hay, const char *valor, const char *pie, SDL_Color cv = BLANCO) {
        relleno(CASILLAS[i], 212 + Y, 132, 66, 12, FONDO);
        borde(CASILLAS[i], 212 + Y, 132, 66, 12, BORDE);
        texto(peq, nombre, CASILLAS[i] + 12, 230 + Y, GRIS, false, 110);
        texto(titulo, hay ? valor : "-", CASILLAS[i] + 12, 252 + Y, hay ? cv : GRIS, false, 110);
        texto(peq, pie, CASILLAS[i] + 12, 269 + Y, GRIS, false, 110);
    };
    u64 bytes = u64(t.trozos) * TROZO;
    bool esc = hasta > T_ESCRIBIR && t.paso != T_LISTO, lec = hasta > T_LEER && t.paso != T_LISTO;
    fmt(v, sizeof v, "%.1f MB/s", mbs(bytes, t.usEsc));
    cas(0, "Escritura", esc, v, "media");
    fmt(v, sizeof v, "%.1f MB/s", mbs(bytes, t.usLec));
    cas(1, "Lectura", lec, v, "media");
    fmt(v, sizeof v, "%.0f por s", t.usPeq ? PEQUENAS * 1e6 / t.usPeq : 0.0);
    fmt(u, sizeof u, fin ? "%.2f ms cada una" : "de 4 KB, salteadas", t.usPeq / 1000.0 / PEQUENAS);
    cas(2, "Lecturas pequeñas", fin, v, u);
    bool comparado = lec || (hasta == T_LEER && t.paso != T_LISTO && t.n > 0) || mal;
    fmt(v, sizeof v, "%llu", (unsigned long long)t.bytesMal);
    cas(3, "Bytes distintos", comparado, v, lec ? "comparado entero" : "de momento", mal ? ROJO : VERDE);
    // Mensaje
    const char *a = "", *b = "";
    char m[96];
    if (t.paso == T_LISTO) {
        a = "Escribe un archivo temporal, lo lee, compara cada byte y lo borra.";
        b = "No toca tus archivos. Comprueba solo esa parte de la tarjeta, no toda.";
    } else if (marcha) {
        a = t.paso == T_ESCRIBIR ? "Escribiendo..." : t.paso == T_LEER ? "Leyendo y comparando..." : "Haciendo lecturas pequeñas...";
        b = "No saques la microSD ni apagues la consola.";
    } else if (t.paso == T_CANCELADO) {
        a = "Has cancelado el test. El archivo temporal ya está borrado.";
        b = mal ? "Ojo: antes de cancelar ya había datos distintos." : "Sin terminar no se puede decir cómo está la tarjeta.";
    } else if (t.paso == T_FALLO) {
        if (t.motivo == TF_ESPACIO) { a = "No hay espacio suficiente en la microSD."; b = "Hace falta el tamaño del test y 1 GB más. Prueba con uno más pequeño."; }
        else if (t.motivo == TF_BATERIA) { a = "Queda poca batería para hacer el test."; b = "Carga la consola por encima del 15 % o conéctala al cargador."; }
        else if (t.motivo == TF_MEMORIA) { a = "No hay memoria libre para el test."; b = "Abre ToolNx desde un juego manteniendo R, no desde el Álbum."; }
        else {
            char k[24];
            codigo(k, sizeof k, t.rc);
            fmt(m, sizeof m, "La microSD dio un error y el test se paró. Código %s.", k);
            a = m;
            b = "Haz una copia de tus datos y repite. Si se repite, revisa la tarjeta en un PC.";
        }
    } else if (mal) {
        a = "La tarjeta devolvió datos distintos a los que se escribieron.";
        b = "Haz una copia de tus datos cuanto antes y no te fíes de esta tarjeta.";
    } else {
        fmt(m, sizeof m, "Sin errores en los %d MB comprobados.", t.trozos * 4);
        a = m;
        b = "No comprueba el resto de la tarjeta ni detecta todas las tarjetas falsas.";
    }
    SDL_Color cm = mal || t.paso == T_FALLO ? ROJO : fin ? VERDE : BORDE;
    relleno(60, 308, 560, 54, 10, FONDO);
    borde(60, 308, 560, 54, 10, cm);
    disco(78, 324, 4, cm);
    texto(peq, a, 92, 328.5f, BLANCO, false, 515);
    texto(peq, b, 92, 348, GRIS, false, 515);
    texto(peq, "La velocidad es la de ahora mismo: en emuMMC el sistema usa la misma tarjeta.", 340, 383, GRIS, true, 560);
    texto(peq, t.paso == T_LISTO ? "Izquierda / derecha: tamaño     A: empezar     B: volver" : marcha ? "B: cancelar" : "A: otra vez     B: volver", 340, 414, GRIS, true);
}

// ---------- Pruebas de hardware ----------
enum { PR_NADA = -1, PR_STICKS, PR_BOTONES, PR_TACTIL, PR_PIXELES, PR_VIBRACION, PR_ALTAVOCES, PR_GIRO, PR_MICROSD, N_PRUEBAS };
static int pruebaAbierta = PR_NADA;  // solo las seis de aqui; sticks y microSD tienen su propia ventana
static int selPrueba = 0;
static bool pruebaHecha[N_PRUEBAS] = {};

// --- Botones: se apunta cada uno que se pulsa ---
struct Boton { u64 mascara; const char *nombre; float x, y, r; int lado; bool rail; };
static const Boton BOTONES[] = {
    {HidNpadButton_ZL, "ZL", 134, 84, 0, 0, false}, {HidNpadButton_L, "L", 134, 106, 0, 0, false},
    {HidNpadButton_Minus, "-", 166, 142, 8, 0, false}, {HidNpadButton_StickL, "Stick", 134, 186, 24, 0, false},
    {HidNpadButton_Up, "Arriba", 134, 242, 11, 0, false}, {HidNpadButton_Right, "Derecha", 158, 266, 11, 0, false},
    {HidNpadButton_Down, "Abajo", 134, 290, 11, 0, false}, {HidNpadButton_Left, "Izquierda", 110, 266, 11, 0, false},
    {HidNpadButton_LeftSL, "SL", 200, 190, 11, 0, true}, {HidNpadButton_LeftSR, "SR", 200, 280, 11, 0, true},
    {HidNpadButton_ZR, "ZR", 546, 84, 0, 1, false}, {HidNpadButton_R, "R", 546, 106, 0, 1, false},
    {HidNpadButton_Plus, "+", 514, 142, 8, 1, false}, {HidNpadButton_X, "X", 546, 162, 11, 1, false},
    {HidNpadButton_A, "A", 570, 186, 11, 1, false}, {HidNpadButton_B, "B", 546, 210, 11, 1, false},
    {HidNpadButton_Y, "Y", 522, 186, 11, 1, false}, {HidNpadButton_StickR, "Stick", 546, 268, 24, 1, false},
    {HidNpadButton_RightSL, "SL", 480, 280, 11, 1, true}, {HidNpadButton_RightSR, "SR", 480, 190, 11, 1, true},
};
static const int N_BOTONES = sizeof BOTONES / sizeof *BOTONES, SALIR_B = 90;
struct PruebaBotones { u64 vistos = 0, ahora = 0; int ultimo = -1, mantenido = 0; bool hay[2] = {}, rail = false, soltado = false; };
static PruebaBotones pBot;
static bool cuentaBoton(const Boton &b) { return pBot.hay[b.lado] && (!b.rail || pBot.rail); }
static void contarBotones(int &hechos, int &total) {
    hechos = total = 0;
    for (const Boton &b : BOTONES) if (cuentaBoton(b)) { total++; if (pBot.vistos & b.mascara) hechos++; }
}
// Devuelve true cuando hay que salir: B mantenido segundo y medio
static bool actualizarBotones(const PadState &pad) {
    sticksConectados(pad, pBot.hay);
    // SL y SR solo se pueden pulsar con los Joy-Con sueltos
    pBot.rail = padGetStyleSet(&pad) & (HidNpadStyleTag_NpadJoyDual | HidNpadStyleTag_NpadJoyLeft | HidNpadStyleTag_NpadJoyRight);
    if (padIsHandheld(&pad)) pBot.rail = false;
    u64 k = padGetButtons(&pad);
    if (!pBot.soltado) { if (!k) pBot.soltado = true; return false; }  // la A con la que se ha entrado no cuenta
    pBot.ahora = k;
    for (int i = 0; i < N_BOTONES; i++) if (k & BOTONES[i].mascara) {
        if (!(pBot.vistos & BOTONES[i].mascara)) pBot.ultimo = i;
        pBot.vistos |= BOTONES[i].mascara;
    }
    pBot.mantenido = (k & HidNpadButton_B) ? pBot.mantenido + 1 : 0;
    return pBot.mantenido >= SALIR_B;
}
static void dibujarBotones() {
    int hechos, total;
    contarBotones(hechos, total);
    bool todos = total && hechos == total;
    relleno(40, 10, 600, 420, 14, TARJETA);
    borde(40, 10, 600, 420, 14, todos ? VERDE : BORDE);
    texto(titulo, "Botones", 70, 48, BLANCO);
    for (int l = 0; l < 2; l++) {
        float x = l ? 496 : 84;
        relleno(x, 122, 100, 230, 34, FONDO);
        borde(x, 122, 100, 230, 34, pBot.hay[l] ? GRIS : BORDE);
        if (!pBot.hay[l]) texto(peq, "No conectado", x + 50, 240, GRIS, true, 90);
    }
    for (const Boton &b : BOTONES) {
        if (!cuentaBoton(b)) continue;
        bool ya = pBot.vistos & b.mascara, ahora = pBot.ahora & b.mascara;
        SDL_Color c = ahora || ya ? VERDE : GRIS, dentro = ahora ? VERDE : ya ? mezcla(VERDE) : TARJETA, ct = ahora ? FONDO : ya ? BLANCO : GRIS;
        if (b.r == 0) {  // gatillos
            relleno(b.x - 34, b.y - 9, 68, 18, 8, dentro);
            borde(b.x - 34, b.y - 9, 68, 18, 8, c);
            texto(peq, b.nombre, b.x, b.y + 4.5f, ct, true);
            continue;
        }
        aro(b.x, b.y, b.r, 1.5f, c, dentro);
        int d = b.mascara == HidNpadButton_Up ? 1 : b.mascara == HidNpadButton_Right ? 0 : b.mascara == HidNpadButton_Down ? 3 : b.mascara == HidNpadButton_Left ? 2 : -1;
        if (d >= 0) {  // cruceta: una flecha
            static const float dx[] = {1,0,-1,0}, dy[] = {0,-1,0,1};
            float px = b.x + dx[d]*3, py = b.y + dy[d]*3;
            for (int s = -1; s <= 1; s += 2) linea(px, py, px - dx[d]*5 + dy[d]*s*5, py - dy[d]*5 + dx[d]*s*5, ct);
        } else if (b.r > 20) { aro(b.x, b.y, 15, 1, c, dentro); }
        else texto(peq, b.nombre, b.x, b.y + 4.5f, ct, true);
    }
    char t[48];
    if (total) {
        snprintf(t, sizeof t, "%d / %d", hechos, total);
        texto(grande, t, 340, 176, BLANCO, true);
        texto(peq, todos ? "Funcionan todos" : "botones pulsados", 340, 200, todos ? VERDE : GRIS, true);
        if (pBot.ultimo >= 0) {
            fmt(t, sizeof t, "Último nuevo: %s", tr(BOTONES[pBot.ultimo].nombre));
            texto(peq, t, 340, 236, BLANCO, true, 230);
        }
        texto(peq, "Pulsa también los dos sticks hacia dentro.", 340, 262, GRIS, true, 240);
        if (!pBot.rail) texto(peq, "SL y SR: solo con los Joy-Con sueltos.", 340, 282, GRIS, true, 240);
    } else texto(peq, "Conecta un mando para empezar.", 340, 200, BLANCO, true, 230);
    texto(peq, "HOME y Captura los usa la consola y no se pueden probar aquí.", 340, 376, GRIS, true, 560);
    texto(peq, "Mantén B para volver", 340, 404, GRIS, true);
    relleno(280, 414, 120, 4, 2, BORDE);
    if (pBot.mantenido) relleno(280, 414, 120.0f * SDL_min(pBot.mantenido, SALIR_B) / SALIR_B, 4, 2, VERDE);
}

// --- Pantalla tactil: 16 x 9 casillas. Solo se marcan los puntos que da la pantalla, sin rellenar huecos ---
static const int TX = 16, TY = 9;
struct PruebaTactil { bool casilla[TX * TY] = {}; int hechas = 0, dedos = 0, maxDedos = 0, quieto = 0; u64 ultima = 0; bool empezado = false; float x[16] = {}, y[16] = {}; };
static PruebaTactil pTac;
static bool enTele() { return appletGetOperationMode() == AppletOperationMode_Console; }
static void actualizarTactil() {
    static HidTouchScreenState e[16];
    size_t n = hidGetTouchScreenStates(e, 16);  // las ultimas lecturas, de la mas nueva a la mas vieja
    pTac.dedos = n ? SDL_clamp(e[0].count, 0, 16) : 0;
    u64 nueva = n ? e[0].sampling_number : pTac.ultima;
    if (!pTac.empezado) {  // el toque con el que se ha entrado no cuenta
        pTac.ultima = nueva;
        if (!pTac.dedos) pTac.empezado = true;
        return;
    }
    for (size_t i = 0; i < n; i++) {
        if (e[i].sampling_number <= pTac.ultima) continue;
        for (int j = 0; j < SDL_clamp(e[i].count, 0, 16); j++) {
            int cx = int(e[i].touches[j].x) * TX / 1280, cy = int(e[i].touches[j].y) * TY / 720;
            if (cx < 0 || cx >= TX || cy < 0 || cy >= TY || pTac.casilla[cy * TX + cx]) continue;
            pTac.casilla[cy * TX + cx] = true;
            pTac.hechas++;
        }
    }
    for (int j = 0; j < pTac.dedos; j++) { pTac.x[j] = e[0].touches[j].x; pTac.y[j] = e[0].touches[j].y; }
    pTac.ultima = nueva;
    pTac.maxDedos = SDL_max(pTac.maxDedos, pTac.dedos);
    pTac.quieto = pTac.dedos ? 0 : pTac.quieto + 1;
}
// Estas dos pruebas ocupan toda la pantalla: se dibujan en pixeles y no en medidas del boceto
static float BX(float p) { return (p - 130) / 1.5f; }
static float BY(float p) { return (p - 30) / 1.5f; }
static void bloque(float x, float y, float w, float h, SDL_Color c) {
    color(c);
    SDL_FRect r = { x * 2, y * 2, w * 2, h * 2 };
    SDL_RenderFillRectsF(ren, &r, 1);
}
static void dibujarTactil() {
    bool todas = pTac.hechas == TX * TY;
    bloque(0, 0, 1280, 720, FONDO);
    for (int i = 0; i < TX * TY; i++)
        bloque(i % TX * 80 + 1, i / TX * 80 + 1, 78, 78, pTac.casilla[i] ? mezcla(VERDE) : TARJETA);
    for (int j = 0; j < pTac.dedos; j++) aro(BX(pTac.x[j]), BY(pTac.y[j]), 26, 2, AZUL, mezcla(AZUL));
    if (pTac.dedos || (pTac.quieto < 45 && pTac.hechas)) return;  // el cartel se quita mientras se toca
    relleno(170, 130, 340, 180, 14, TARJETA);
    borde(170, 130, 340, 180, 14, todas ? VERDE : BORDE);
    texto(titulo, "Pantalla táctil", 340, 162, BLANCO, true);
    if (enTele()) {
        texto(peq, "Solo funciona en modo portátil.", 340, 200, BLANCO, true, 310);
        texto(peq, "Saca la consola del dock para probarla.", 340, 220, GRIS, true, 310);
        texto(peq, "B: volver", 340, 290, GRIS, true);
        return;
    }
    char t[64];
    snprintf(t, sizeof t, "%d / %d", pTac.hechas, TX * TY);
    texto(grande, t, 340, 200, todas ? VERDE : BLANCO, true);
    texto(peq, todas ? "Responde toda la pantalla" : pTac.hechas ? "Las casillas oscuras aún no han respondido" : "Pasa el dedo por toda la pantalla", 340, 224, BLANCO, true, 310);
    fmt(t, sizeof t, "Dedos a la vez: %d", pTac.maxDedos);
    texto(peq, t, 340, 246, GRIS, true);
    texto(peq, "A: borrar     B: volver", 340, 290, GRIS, true);
}

// --- Pixeles: colores a pantalla completa ---
struct PruebaPixeles { int color = 0, fotogramas = 0; };
static PruebaPixeles pPix;
static const int N_COLORES = 6;
static void cambiarColor(int paso) {
    pPix.color = (pPix.color + N_COLORES + paso) % N_COLORES;
    if (paso) pruebaHecha[PR_PIXELES] = true;
}
static void dibujarPixeles() {
    static const SDL_Color C[N_COLORES] = {{255,255,255,255}, {0,0,0,255}, {255,0,0,255}, {0,255,0,255}, {0,0,255,255}, {128,128,128,255}};
    bloque(0, 0, 1280, 720, C[pPix.color]);
    if (pPix.fotogramas++ > 240) return;  // las instrucciones se van solas para no tapar nada
    relleno(130, 150, 420, 140, 14, TARJETA);
    borde(130, 150, 420, 140, 14, BORDE);
    texto(titulo, "Píxeles", 340, 182, BLANCO, true);
    texto(peq, "Busca puntos que no cambien de color o se queden apagados.", 340, 210, BLANCO, true, 390);
    texto(peq, enTele() ? "Ahora mismo estás probando la tele, no la consola." : "Este aviso se quita solo en unos segundos.", 340, 230, GRIS, true, 390);
    texto(peq, "A o tocar: siguiente color     B: volver", 340, 270, GRIS, true, 390);
}

// --- Dibujo de un mando, para Mandos y Vibracion ---
enum { M_IZQ, M_DER, M_PRO, M_CONSOLA };  // que se dibuja
struct Mando { int tipo = M_IZQ, nivel = 0; bool unido = false, cable = false, cargando = false, enchufado = false, hayColor = false; SDL_Color cuerpo = {}, botones = {}; };
static void dibujarMando(const Mando &m, float x, float y, float e, SDL_Color contorno) {  // x, y es el centro
    SDL_Color c = m.cuerpo, b = m.botones;
    if (!m.hayColor) { c = TARJETA; b = GRIS; }
    if (m.tipo == M_PRO) {
        for (int s = 1; s >= 0; s--) {  // primero todo un poco mas grande, y asi queda el borde
            SDL_Color k = s ? contorno : c;
            float g = s ? 1.2f : 0;
            relleno(x - 40*e - g, y - 27*e - g, 80*e + 2*g, 42*e + 2*g, 17*e + g, k);
            for (int i = 0; i <= 12; i++) {  // asas: se estrechan y se abren hacia abajo
                float u = i / 12.0f, r = (15 - 5*u)*e + g, ax = (29 + 11*u)*e, ay = (-8 + 32*u)*e;
                disco(x - ax, y + ay, r, k); disco(x + ax, y + ay, r, k);
            }
        }
        aro(x - 24*e, y - 11*e, 7.5f*e, 1.5f*e, b, c); disco(x - 24*e, y - 11*e, 4.5f*e, b);
        aro(x + 12*e, y + 4*e, 7.5f*e, 1.5f*e, b, c); disco(x + 12*e, y + 4*e, 4.5f*e, b);
        relleno(x - 19*e, y + 2*e, 14*e, 4.4f*e, 1, b); relleno(x - 14.2f*e, y - 2.8f*e, 4.4f*e, 14*e, 1, b);
        disco(x + 25*e, y - 17*e, 3*e, b); disco(x + 25*e, y - 5*e, 3*e, b); disco(x + 19*e, y - 11*e, 3*e, b); disco(x + 31*e, y - 11*e, 3*e, b);
        relleno(x - 11*e, y - 18*e, 5*e, 1.6f*e, 0.5f, b);
        relleno(x + 6*e, y - 18*e, 5*e, 1.6f*e, 0.5f, b); relleno(x + 7.7f*e, y - 19.7f*e, 1.6f*e, 5*e, 0.5f, b);
        return;
    }
    // Joy-Con: redondo por fuera y recto por el lado del rail. El derecho es el reflejo del izquierdo
    bool der = m.tipo == M_DER;
    float k = der ? -1 : 1;
    auto caja = [&](float a, float yy, float w, float h, float r, SDL_Color q) { relleno(der ? x - (a + w)*e : x + a*e, y + yy*e, w*e, h*e, r*e, q); };
    static const SDL_Color RAIL = {92,92,90,255}, GATILLO = {70,70,68,255};
    float g = 1.2f / e;
    caja(-13, -47.5f, 24, 14, 9, GATILLO);                                    // L o R, asoma por arriba
    caja(15, -34, 6, 70, 1.5f, RAIL);                                         // rail
    caja(18.2f, -20, 1.8f, 9, 0.8f, FONDO); caja(18.2f, 11, 1.8f, 9, 0.8f, FONDO);  // SL y SR
    caja(-17 - g, -44 - g, 34 + 2*g, 88 + 2*g, 17 + g, contorno); caja(0, -44 - g, 17 + g, 88 + 2*g, 2.5f + g, contorno);
    caja(-17, -44, 34, 88, 17, c); caja(0, -44, 17, 88, 2.5f, c);
    float palo = y + (der ? 7 : -19)*e, cruz = y + (der ? -19 : 7)*e, cx = x - 1.5f*k*e;
    aro(cx, palo, 9.5f*e, 1.6f*e, b, c); disco(cx, palo, 6*e, b);
    disco(cx, cruz - 7.5f*e, 3.4f*e, b); disco(cx, cruz + 7.5f*e, 3.4f*e, b); disco(cx - 7.5f*e, cruz, 3.4f*e, b); disco(cx + 7.5f*e, cruz, 3.4f*e, b);
    caja(6, -37, 7, 2, 0.6f, b);                                              // - o +
    if (der) { caja(8.5f, -39.5f, 2, 7, 0.6f, b); aro(x - 7*e, y + 28*e, 3.6f*e, 1.2f*e, b, c); }  // HOME
    else caja(4, 25, 6, 6, 1.2f, b);                                          // Captura
}
// --- Vibracion ---
struct PruebaVibracion { int fuerza = 1; bool izq = false, der = false, permitida = true; HidVibrationDeviceHandle asa[2]; int asas = 0; u32 estilo = 0; bool enMano = false, lista = false; Result rc = 0; };
static PruebaVibracion pVib;
static void mandarVibracion(bool izq, bool der) {
    static const float FUERZA[] = {0.2f, 0.45f, 0.8f};
    if (!pVib.asas) return;
    HidVibrationValue v[2];
    for (int i = 0; i < 2; i++) {
        // Con un solo Joy-Con hay un unico motor
        bool si = pVib.asas == 1 ? izq || der : i ? der : izq;
        v[i] = { si ? FUERZA[pVib.fuerza] : 0.0f, 160.0f, si ? FUERZA[pVib.fuerza] : 0.0f, 320.0f };
    }
    hidSendVibrationValues(pVib.asa, v, pVib.asas);
}
static void pararVibracion() {
    if (pVib.lista) mandarVibracion(false, false);
    pVib.izq = pVib.der = false;
}
static void actualizarVibracion(const PadState &pad) {
    u32 estilo = padGetStyleSet(&pad);
    bool mano = padIsHandheld(&pad);
    if (!pVib.lista || estilo != pVib.estilo || mano != pVib.enMano) {  // mando nuevo
        pararVibracion();
        pVib.estilo = estilo; pVib.enMano = mano; pVib.lista = true; pVib.asas = 0; pVib.rc = 0;
        HidNpadStyleTag s = mano ? HidNpadStyleTag_NpadHandheld : (estilo & HidNpadStyleTag_NpadFullKey) ? HidNpadStyleTag_NpadFullKey
            : (estilo & HidNpadStyleTag_NpadJoyDual) ? HidNpadStyleTag_NpadJoyDual : (estilo & HidNpadStyleTag_NpadJoyLeft) ? HidNpadStyleTag_NpadJoyLeft : HidNpadStyleTag_NpadJoyRight;
        int n = s == HidNpadStyleTag_NpadJoyLeft || s == HidNpadStyleTag_NpadJoyRight ? 1 : 2;
        if (padIsConnected(&pad) && !(esLite && mano)) {
            pVib.rc = hidInitializeVibrationDevices(pVib.asa, n, mano ? HidNpadIdType_Handheld : HidNpadIdType_No1, s);
            if (R_SUCCEEDED(pVib.rc)) pVib.asas = n;
        }
        pVib.permitida = true;
        hidIsVibrationPermitted(&pVib.permitida);
    }
    u64 k = padGetButtons(&pad);
    bool izq = k & (HidNpadButton_L | HidNpadButton_ZL), der = k & (HidNpadButton_R | HidNpadButton_ZR);
    if (k & HidNpadButton_X) izq = der = true;
    if (izq != pVib.izq || der != pVib.der) mandarVibracion(izq, der);
    if ((izq || der) && pVib.asas) pruebaHecha[PR_VIBRACION] = true;
    pVib.izq = izq; pVib.der = der;
}
static void dibujarVibracion() {
    relleno(40, 10, 600, 420, 14, TARJETA);
    borde(40, 10, 600, 420, 14, BORDE);
    texto(titulo, "Vibración", 70, 48, BLANCO);
    bool lite = esLite && pVib.enMano, una = pVib.asas == 1;
    for (int l = 0; l < 2; l++) {
        float x = l ? 350 : 60, cx = x + 135;
        bool ahora = pVib.asas && (una ? pVib.izq || pVib.der : l ? pVib.der : pVib.izq);
        SDL_Color c = ahora ? VERDE : pVib.asas ? GRIS : BORDE;
        relleno(x, 70, 270, 170, 12, FONDO);
        borde(x, 70, 270, 170, 12, ahora ? VERDE : BORDE);
        texto(peq, l ? "Mando derecho" : "Mando izquierdo", x + 14, 92, BLANCO);
        float t = ahora ? 2.5f * SDL_sinf(segundos() * 60) : 0;
        Mando m;
        m.tipo = l ? M_DER : M_IZQ; m.hayColor = true; m.cuerpo = ahora ? mezcla(VERDE) : TARJETA; m.botones = c;
        dibujarMando(m, cx + t, 155, 1.0f, c);
        if (ahora) for (int i = 0; i <= pVib.fuerza; i++) {
            arco(cx, 154, 40 + i*10, 1, 30, -30, VERDE);
            arco(cx, 154, 40 + i*10, 1, 210, 150, VERDE);
        }
        texto(peq, l ? "Mantén R o ZR" : "Mantén L o ZL", cx, 224, GRIS, true);
    }
    static const char *F[] = {"Suave", "Media", "Fuerte"};
    texto(peq, "Fuerza", 74, 274, GRIS);
    for (int i = 0; i < 3; i++) {
        float x = 150 + i * 100;
        relleno(x, 256, 92, 28, 14, i == pVib.fuerza ? mezcla(VERDE) : FONDO);
        borde(x, 256, 92, 28, 14, i == pVib.fuerza ? VERDE : BORDE);
        texto(peq, F[i], x + 46, 274.5f, i == pVib.fuerza ? BLANCO : GRIS, true, 80);
    }
    const char *a = "Mantén pulsado y nota si vibra igual en los dos lados.", *b = "ToolNx no puede medirlo: eso lo decides tú.";
    char m[64];
    SDL_Color c = BORDE;
    if (lite) { a = "La Switch Lite no tiene vibración."; b = "Se puede probar con unos Joy-Con o un mando Pro conectados."; c = AMBAR; }
    else if (R_FAILED(pVib.rc)) {
        char k[24];
        codigo(k, sizeof k, pVib.rc);
        fmt(m, sizeof m, "Código %s", k);
        a = "La consola no dejó usar la vibración de este mando."; b = m; c = AMBAR;
    }
    else if (!pVib.asas) { a = "Conecta un mando para empezar."; b = ""; }
    else if (!pVib.permitida) { a = "La vibración está desactivada en la consola."; b = "Actívala en Configuración > Mandos y sensores."; c = AMBAR; }
    else if (una) b = "Con un solo Joy-Con vibra el mismo con cualquiera de los botones.";
    relleno(60, 300, 560, 54, 10, FONDO);
    borde(60, 300, 560, 54, 10, c);
    disco(78, 316, 4, c);
    texto(peq, a, 92, 320.5f, BLANCO, false, 515);
    if (*b) texto(peq, b, 92, 340, GRIS, false, 515);
    texto(peq, "X: los dos a la vez     Izquierda / derecha: fuerza     B: volver", 340, 414, GRIS, true, 560);
}

// --- Altavoces: un segundo de tono en cada lado ---
enum { S_IZQ, S_DER, S_AMBOS, S_BARRIDO };
struct PruebaSonido { bool listo = false; int sonando = -1; u32 hasta = 0; Result rc = 0; };
static PruebaSonido pSon;
static AudioOutBuffer bufSonido;
static s16 *muestras = nullptr;
static const u32 HZ = 48000;
static const size_t TAM_SONIDO = 0x60000;  // sitio para dos segundos en estereo
static void cerrarSonido() {
    if (pSon.listo) { audoutStopAudioOut(); audoutExit(); }
    pSon = PruebaSonido();
    free(muestras);
    muestras = nullptr;
}
static void abrirSonido() {
    cerrarSonido();
    muestras = (s16 *)aligned_alloc(0x1000, TAM_SONIDO);
    if (!muestras) { pSon.rc = MAKERESULT(Module_Libnx, LibnxError_OutOfMemory); return; }
    pSon.rc = audoutInitialize();
    if (R_FAILED(pSon.rc)) return;
    pSon.rc = audoutStartAudioOut();
    if (R_FAILED(pSon.rc)) audoutExit();
    else pSon.listo = true;
}
static void sonar(int cual) {
    if (!pSon.listo || pSon.sonando >= 0) return;
    u32 n = cual == S_BARRIDO ? HZ * 2 : HZ;
    double fase = 0;
    for (u32 i = 0; i < n; i++) {
        double t = double(i) / n, f = cual == S_BARRIDO ? 150 * std::pow(6000 / 150.0, t) : 440;
        fase += 2 * M_PI * f / HZ;
        double borde_ = SDL_min(1.0, SDL_min(i, n - 1 - i) / 960.0);  // entra y sale suave, sin chasquido
        s16 v = s16(std::sin(fase) * borde_ * 9000);                  // un 27 % del maximo
        muestras[i*2] = cual == S_DER ? 0 : v;
        muestras[i*2 + 1] = cual == S_IZQ ? 0 : v;
    }
    size_t bytes = n * 4;
    memset(&bufSonido, 0, sizeof bufSonido);
    bufSonido.buffer = muestras;
    bufSonido.buffer_size = (bytes + 0xFFF) & ~size_t(0xFFF);
    bufSonido.data_size = bytes;
    AudioOutBuffer *viejo;
    u32 cuantos = 0;
    audoutGetReleasedAudioOutBuffer(&viejo, &cuantos);  // recoge el anterior
    pSon.rc = audoutAppendAudioOutBuffer(&bufSonido);
    if (R_FAILED(pSon.rc)) return;
    pSon.sonando = cual;
    pSon.hasta = SDL_GetTicks() + n * 1000 / HZ + 150;
    pruebaHecha[PR_ALTAVOCES] = true;
}
static void dibujarAltavoces() {
    if (pSon.sonando >= 0 && s32(SDL_GetTicks() - pSon.hasta) >= 0) pSon.sonando = -1;
    relleno(40, 10, 600, 420, 14, TARJETA);
    borde(40, 10, 600, 420, 14, BORDE);
    texto(titulo, "Altavoces", 70, 48, BLANCO);
    for (int l = 0; l < 2; l++) {
        float x = l ? 350 : 60, cx = x + 135;
        bool ahora = pSon.sonando >= 0 && pSon.sonando != (l ? S_IZQ : S_DER);
        SDL_Color c = ahora ? VERDE : GRIS;
        relleno(x, 70, 270, 170, 12, FONDO);
        borde(x, 70, 270, 170, 12, ahora ? VERDE : BORDE);
        texto(peq, l ? "Altavoz derecho" : "Altavoz izquierdo", x + 14, 92, BLANCO);
        aro(cx, 154, 34, 1.5f, c, TARJETA);
        aro(cx, 154, 20, 1.5f, c, ahora ? mezcla(VERDE) : FONDO);
        disco(cx, 154, 6, c);
        if (ahora) for (int i = 0; i < 3; i++) {
            float r = 40 + SDL_fmodf(segundos() * 24 + i * 9, 27);
            arco(cx, 154, r, 1, 35, -35, entre(VERDE, FONDO, (r - 40) / 27));
            arco(cx, 154, r, 1, 215, 145, entre(VERDE, FONDO, (r - 40) / 27));
        }
        texto(peq, l ? "R: probar" : "L: probar", cx, 224, GRIS, true);
    }
    char m[64];
    const char *a = "Escucha si suena solo el lado que se ilumina, claro y sin zumbidos.", *b = "ToolNx no puede oírlo: eso lo decides tú. Sube el volumen poco a poco.";
    SDL_Color c = BORDE;
    if (R_FAILED(pSon.rc)) {
        char k[24];
        codigo(k, sizeof k, pSon.rc);
        fmt(m, sizeof m, "Código %s", k);
        a = "La consola no dejó usar el sonido."; b = m; c = AMBAR;
    }
    relleno(60, 262, 560, 54, 10, FONDO);
    borde(60, 262, 560, 54, 10, c);
    disco(78, 278, 4, c);
    texto(peq, a, 92, 282.5f, BLANCO, false, 515);
    texto(peq, b, 92, 302, GRIS, false, 515);
    texto(peq, "Con auriculares o en la tele, el sonido sale por ahí.", 340, 344, GRIS, true, 560);
    texto(peq, "A: los dos     X: de grave a agudo     B: volver", 340, 414, GRIS, true, 560);
}

// --- Mandos: lo que la consola sabe de cada uno. Solo se lee ---
static Mando mandos[4];
static int nMandos = 0;
static const char *nombreMando(int tipo) {
    static const char *N[] = {"Joy-Con izquierdo", "Joy-Con derecho", "Mando Pro o compatible", "Consola con los controles"};
    return N[tipo];
}
static SDL_Color colorMando(u32 c) { return {Uint8(c), Uint8(c >> 8), Uint8(c >> 16), 255}; }  // viene como RGBA
static void anotarMando(int tipo, bool unido, bool cable, const HidPowerInfo &p, Result rcColor, const HidNpadControllerColor &c) {
    if (nMandos == 4) return;
    Mando &m = mandos[nMandos++];
    m = Mando();
    m.tipo = tipo; m.unido = unido; m.cable = cable;
    m.nivel = SDL_min(int(p.battery_level), 4);
    m.cargando = p.is_charging; m.enchufado = p.is_powered;
    m.hayColor = R_SUCCEEDED(rcColor);
    if (m.hayColor) { m.cuerpo = colorMando(c.main); m.botones = colorMando(c.sub); }
}
static void leerMandos() {
    nMandos = 0;
    // En la Lite los controles son parte de la consola: no tienen bateria propia
    static const HidNpadIdType QUIEN[] = {HidNpadIdType_Handheld, HidNpadIdType_No1};
    for (HidNpadIdType id : QUIEN) {
        bool unido = id == HidNpadIdType_Handheld;
        if (unido && esLite) continue;
        u32 estilo = hidGetNpadStyleSet(id), piezas = hidGetNpadDeviceType(id);
        HidNpadControllerColor a = {}, b = {};
        HidPowerInfo pa = {}, pb = {};
        if (estilo & HidNpadStyleTag_NpadFullKey) {
            HidNpadFullKeyState s = {};
            bool cable = hidGetNpadStatesFullKey(id, &s, 1) && (s.attributes & HidNpadAttribute_IsWired);
            hidGetNpadPowerInfoSingle(id, &pa);
            Result rc = hidGetNpadControllerColorSingle(id, &a);
            anotarMando(M_PRO, false, cable, pa, rc, a);
        } else if (estilo & (HidNpadStyleTag_NpadHandheld | HidNpadStyleTag_NpadJoyDual | HidNpadStyleTag_NpadJoyLeft | HidNpadStyleTag_NpadJoyRight)) {
            bool izq = piezas & (HidDeviceTypeBits_HandheldLeft | HidDeviceTypeBits_JoyLeft), der = piezas & (HidDeviceTypeBits_HandheldRight | HidDeviceTypeBits_JoyRight);
            // Un Joy-Con suelto usado solo da su bateria y su color como mando entero
            bool solo = estilo & (HidNpadStyleTag_NpadJoyLeft | HidNpadStyleTag_NpadJoyRight);
            Result rc;
            if (solo) { hidGetNpadPowerInfoSingle(id, &pa); pb = pa; rc = hidGetNpadControllerColorSplit(id, &a, &b); }
            else { hidGetNpadPowerInfoSplit(id, &pa, &pb); rc = hidGetNpadControllerColorSplit(id, &a, &b); }
            if (izq) anotarMando(M_IZQ, unido, false, pa, rc, a);
            if (der) anotarMando(M_DER, unido, false, pb, rc, b);
        }
    }
}
static void dibujarMandos() {
    leerMandos();
    relleno(40, 10, 600, 420, 14, TARJETA);
    borde(40, 10, 600, 420, 14, BORDE);
    texto(titulo, "Mandos", 70, 48, BLANCO);
    textoDerecha(peq, "Se actualiza solo", 610, 47, GRIS);
    bool dos = nMandos > 2;
    float alto = dos ? 118 : 240, e = dos ? 1.05f : 1.75f;
    if (!nMandos) {
        relleno(60, 64, 560, 240, 12, FONDO);
        borde(60, 64, 560, 240, 12, BORDE);
        texto(peq, esLite ? "Los controles de la Switch Lite son parte de la consola." : "No hay ningún mando conectado.", 340, 178, BLANCO, true, 520);
        texto(peq, esLite ? "No tienen batería propia. Conecta un mando para ver la suya." : "Conecta uno y aparecerá aquí.", 340, 200, GRIS, true, 520);
    }
    for (int i = 0; i < nMandos; i++) {
        const Mando &m = mandos[i];
        // Con uno solo, la tarjeta ocupa todo el ancho; con tres, la ultima
        bool ancha = i == nMandos - 1 && i % 2 == 0;
        float x = i % 2 ? 346 : 60, y = 64 + i / 2 * 126, w = ancha ? 560 : 274;
        SDL_Color c = m.nivel == 0 ? ROJO : m.nivel == 1 ? AMBAR : VERDE;
        relleno(x, y, w, alto, 12, FONDO);
        borde(x, y, w, alto, 12, BORDE);
        float mx = x + (ancha ? 160 : m.tipo == M_PRO ? 62 : dos ? 44 : 54), tx = ancha ? x + 270 : x + (m.tipo == M_PRO ? 122 : dos ? 84 : 104), my = y + alto/2, aw = x + w - 14 - tx;
        dibujarMando(m, mx, my, !ancha && m.tipo == M_PRO ? 1.05f : e, GRIS);
        texto(peq, nombreMando(m.tipo), tx, my - 36, BLANCO, false, aw);
        for (int k = 0; k < 4; k++) relleno(tx + k*32, my - 22, 28, 12, 3, k < m.nivel ? c : BORDE);
        char t[48];
        fmt(t, sizeof t, "Batería: nivel %d de 4", m.nivel);
        texto(peq, t, tx, my + 9, m.nivel < 2 ? c : BLANCO, false, aw);
        texto(peq, m.cargando ? "cargando" : m.enchufado ? "enchufado, no está cargando" : "sin cargar", tx, my + 28, m.cargando ? VERDE : GRIS, false, aw);
        texto(peq, m.unido ? "unido a la consola" : m.cable ? "conectado por cable" : "sin cable", tx, my + 47, GRIS, false, aw);
    }
    relleno(60, 318, 560, 54, 10, FONDO);
    borde(60, 318, 560, 54, 10, BORDE);
    disco(78, 334, 4, BORDE);
    texto(peq, "La consola solo da 5 niveles de batería, del 0 al 4. No hay un porcentaje.", 92, 338.5f, BLANCO, false, 515);
    texto(peq, "Tampoco dice cómo está de gastada la batería del mando.", 92, 358, GRIS, false, 515);
    texto(peq, "Salen los mandos unidos a la consola y el del jugador 1.", 340, 391, GRIS, true, 560);
    texto(peq, "B: volver", 340, 414, GRIS, true);
}

// --- Giroscopio: primero quieto y luego girando. Se lee lo mismo que reciben los juegos ---
// La consola da la velocidad de giro en vueltas por segundo y la aceleracion en G
static const u32 QUIETO_MS = 3000, TARDA_MS = 12000;
static const float GIRO_MIN = 0.2f;  // 72 grados por segundo: un giro hecho a proposito
struct SensorGiro {
    int tipo = M_PRO, n = 0;
    bool vivo = false, medido = false;
    u64 ultima = 0;
    u32 desde = 0, inicio = 0;           // comienzo de este intento y de la prueba
    double suma[3] = {};
    float minimo[6] = {}, maximo[6] = {};
    float reposo = 0, temblor = 0;       // grados por segundo
    u8 giros = 0;                        // un bit por eje y sentido
    float ejes[3][3] = {{1,0,0},{0,1,0},{0,0,1}};
};
struct PruebaGiro { HidSixAxisSensorHandle asa[2]; SensorGiro s[2]; int n = 0; u32 estilo = 0; bool enMano = false, lista = false; Result rc = 0; };
static PruebaGiro pGiro, ultimoGiro;
static bool hayGiro = false;
static void pararGiro() {
    for (int i = 0; i < pGiro.n; i++) hidStopSixAxisSensor(pGiro.asa[i]);
    pGiro.n = 0;
    pGiro.lista = false;
}
static void anotarGiro(SensorGiro &s, const HidSixAxisSensorState &e, u32 ahora) {
    const float v[6] = {e.angular_velocity.x, e.angular_velocity.y, e.angular_velocity.z, e.acceleration.x, e.acceleration.y, e.acceleration.z};
    for (float f : v) if (!std::isfinite(f)) return;
    bool valida = false;
    for (int i = 0; i < 9; i++) { float f = e.direction.direction[i / 3][i % 3]; if (!std::isfinite(f)) return; if (f != 0) valida = true; }
    if (valida) for (int i = 0; i < 9; i++) s.ejes[i / 3][i % 3] = SDL_clamp(e.direction.direction[i / 3][i % 3], -1.0f, 1.0f);
    if (!s.medido) {
        // Si algo cambia es que se esta moviendo: se vuelve a empezar. Un giro constante, en cambio, es justo lo que se busca
        bool movido = !s.n;
        for (int i = 0; i < 6; i++) {
            if (!s.n) s.minimo[i] = s.maximo[i] = v[i];
            s.minimo[i] = SDL_min(s.minimo[i], v[i]); s.maximo[i] = SDL_max(s.maximo[i], v[i]);
            if (s.maximo[i] - s.minimo[i] > 0.06f) movido = true;
        }
        if (movido) {
            for (int i = 0; i < 6; i++) s.minimo[i] = s.maximo[i] = v[i];
            s.suma[0] = s.suma[1] = s.suma[2] = 0;
            s.n = 0; s.desde = ahora;
        }
        for (int i = 0; i < 3; i++) s.suma[i] += v[i];
        s.n++;
        if (ahora - s.desde >= QUIETO_MS && s.n >= 60) {
            double q = 0;
            float t = 0;
            for (int i = 0; i < 3; i++) { double m = s.suma[i] / s.n; q += m * m; t = SDL_max(t, s.maximo[i] - s.minimo[i]); }
            s.reposo = float(std::sqrt(q) * 360); s.temblor = t * 360;
            s.medido = true;
        }
    }
    if (s.medido || ahora - s.inicio > TARDA_MS)
        for (int i = 0; i < 3; i++) { if (v[i] > GIRO_MIN) s.giros |= 1 << (i*2); if (v[i] < -GIRO_MIN) s.giros |= 2 << (i*2); }
}
static void actualizarGiro(const PadState &pad) {
    u32 estilo = padGetStyleSet(&pad), ahora = SDL_GetTicks();
    bool mano = padIsHandheld(&pad);
    if (!pGiro.lista || estilo != pGiro.estilo || mano != pGiro.enMano) {  // mando nuevo
        pararGiro();
        pGiro = PruebaGiro();
        pGiro.estilo = estilo; pGiro.enMano = mano; pGiro.lista = true;
        HidNpadStyleTag s = mano ? HidNpadStyleTag_NpadHandheld : (estilo & HidNpadStyleTag_NpadFullKey) ? HidNpadStyleTag_NpadFullKey
            : (estilo & HidNpadStyleTag_NpadJoyDual) ? HidNpadStyleTag_NpadJoyDual : (estilo & HidNpadStyleTag_NpadJoyLeft) ? HidNpadStyleTag_NpadJoyLeft : HidNpadStyleTag_NpadJoyRight;
        int n = s == HidNpadStyleTag_NpadJoyDual ? 2 : 1;
        if (padIsConnected(&pad)) {
            pGiro.rc = hidGetSixAxisSensorHandles(pGiro.asa, n, mano ? HidNpadIdType_Handheld : HidNpadIdType_No1, s);
            for (int i = 0; i < n && R_SUCCEEDED(pGiro.rc); i++) {
                pGiro.rc = hidStartSixAxisSensor(pGiro.asa[i]);
                if (R_FAILED(pGiro.rc)) break;
                pGiro.s[i].tipo = mano ? M_CONSOLA : n == 2 ? (i ? M_DER : M_IZQ) : s == HidNpadStyleTag_NpadJoyLeft ? M_IZQ : s == HidNpadStyleTag_NpadJoyRight ? M_DER : M_PRO;
                pGiro.s[i].inicio = pGiro.s[i].desde = ahora;
                pGiro.n = i + 1;
            }
        }
    }
    for (int i = 0; i < pGiro.n; i++) {
        SensorGiro &s = pGiro.s[i];
        static HidSixAxisSensorState e[16];
        size_t n = hidGetSixAxisSensorStates(pGiro.asa[i], e, 16);  // de la mas nueva a la mas vieja
        s.vivo = n && (e[0].attributes & HidSixAxisSensorAttribute_IsConnected);
        if (!s.vivo) { s.n = 0; continue; }
        for (size_t k = n; k-- > 0; ) {
            // Las interpoladas las inventa la consola cuando se pierde una: no cuentan
            if (e[k].sampling_number <= s.ultima || (e[k].attributes & HidSixAxisSensorAttribute_IsInterpolated)) continue;
            anotarGiro(s, e[k], ahora);
        }
        s.ultima = SDL_max(s.ultima, u64(e[0].sampling_number));
        if (s.medido) { ultimoGiro = pGiro; hayGiro = true; }
    }
}
static int nivelReposo(const SensorGiro &s) { return s.reposo < 1 ? 0 : s.reposo < 3 ? 1 : 2; }
// Contorno de cada mando visto desde arriba, con el lado izquierdo redondeado. El derecho es el reflejo
static int contornoGiro(int tipo, float (*p)[2]) {
    static const float PRO[][2] = {{-26,25},{26,25},{36,20},{42,8},{47,-16},{46,-27},{38,-30},{31,-24},{25,-13},{-25,-13},{-31,-24},{-38,-30},{-46,-27},{-47,-16},{-42,8},{-36,20}};
    int n = 0;
    auto esquina = [&](float cx, float cy, float r, int desde) {
        for (int i = 0; i <= 5; i++) { float a = (desde + i*18) * float(M_PI) / 180; p[n][0] = cx + r*SDL_cosf(a); p[n++][1] = cy + r*SDL_sinf(a); }
    };
    if (tipo == M_PRO) { for (auto &q : PRO) { p[n][0] = q[0]; p[n++][1] = q[1]; } return n; }
    if (tipo == M_CONSOLA) { esquina(46, 11, 16, 0); esquina(-46, 11, 16, 90); esquina(-46, -11, 16, 180); esquina(46, -11, 16, 270); return n; }
    p[n][0] = 15; p[n++][1] = -40; p[n][0] = 15; p[n++][1] = 40;
    esquina(0, 25, 15, 90); esquina(0, -25, 15, 180);
    if (tipo == M_DER) for (int i = 0; i < n; i++) p[i][0] = -p[i][0];
    return n;
}
// Un mando sencillo en 3D que se mueve con el de verdad
static void dibujarGirado(const SensorGiro &s, float x, float y, float z, SDL_Color c) {
    static const float GROSOR[4] = {6, 6, 9, 5};
    float p[24][2], alto = GROSOR[s.tipo];
    auto punto = [&](float a, float b, float g, float &sx, float &sy) {
        float w[3];
        for (int i = 0; i < 3; i++) w[i] = a * s.ejes[0][i] + b * s.ejes[1][i] + g * s.ejes[2][i];
        sx = x + w[0] * z; sy = y - (w[1] * 0.77f + w[2] * 0.64f) * z;  // visto desde atras y un poco desde arriba
    };
    int n = contornoGiro(s.tipo, p);
    float ax[24], ay[24], bx[24], by[24];
    for (int i = 0; i < n; i++) { punto(p[i][0], p[i][1], alto, ax[i], ay[i]); punto(p[i][0], p[i][1], -alto, bx[i], by[i]); }
    for (int i = 0; i < n; i++) {
        int j = (i + 1) % n;
        linea(bx[i], by[i], bx[j], by[j], BORDE);
        if (i % 3 == 0) linea(ax[i], ay[i], bx[i], by[i], BORDE);
    }
    for (int i = 0; i < n; i++) linea(ax[i], ay[i], ax[(i + 1) % n], ay[(i + 1) % n], c);  // la cara de arriba, encima
    float a, b;
    auto boton = [&](float px, float py, float r) { punto(px, py, alto, a, b); disco(a, b, r * z, c); };
    auto cuatro = [&](float px, float py, float d) { boton(px, py + d, 1.8f); boton(px, py - d, 1.8f); boton(px + d, py, 1.8f); boton(px - d, py, 1.8f); };
    if (s.tipo == M_CONSOLA) {  // la pantalla
        static const float P[4][2] = {{-41,-21},{41,-21},{41,21},{-41,21}};
        for (int i = 0; i < 4; i++) {
            float d, f;
            punto(P[i][0], P[i][1], alto, a, b); punto(P[(i + 1) % 4][0], P[(i + 1) % 4][1], alto, d, f);
            linea(a, b, d, f, GRIS);
        }
        boton(-52, 9, 5); cuatro(-52, -8, 4.5f); cuatro(52, 9, 4.5f); boton(52, -8, 5);
    } else if (s.tipo == M_PRO) { boton(-24, 11, 5); cuatro(-12, -3, 4.5f); cuatro(25, 11, 5); boton(12, -3, 5); }
    else if (s.tipo == M_IZQ) { boton(-1, 17, 5.5f); cuatro(-1, -7, 5.5f); }
    else { cuatro(1, 17, 5.5f); boton(1, -7, 5.5f); }
}
static void dibujarGiro() {
    relleno(40, 10, 600, 420, 14, TARJETA);
    borde(40, 10, 600, 420, 14, BORDE);
    texto(titulo, "Giroscopio", 70, 48, BLANCO);
    int n = pGiro.n;
    bool todos = n > 0, medidos = n > 0, tarda = false, vivos = n > 0;
    int peor = 0;
    for (int i = 0; i < n; i++) {
        const SensorGiro &s = pGiro.s[i];
        if (!s.vivo) vivos = false;
        if (!s.medido) { medidos = false; if (s.vivo && SDL_GetTicks() - s.inicio > TARDA_MS) tarda = true; }
        else peor = SDL_max(peor, nivelReposo(s));
        if (!s.medido || s.giros != 63) todos = false;
    }
    if (!n) {
        relleno(60, 64, 560, 240, 12, FONDO);
        borde(60, 64, 560, 240, 12, BORDE);
        texto(peq, "Conecta un mando para empezar.", 340, 188, BLANCO, true, 520);
    }
    char t[64];
    for (int i = 0; i < n; i++) {
        const SensorGiro &s = pGiro.s[i];
        float w = n == 2 ? 274 : 560, x = i ? 346 : 60, dx = n == 2 ? x + 137 : x + 140, tx = n == 2 ? x + 14 : x + 290, ty = n == 2 ? 190 : 122, aw = 246;
        SDL_Color c = !s.vivo ? BORDE : !s.medido ? AMBAR : colorNivel(nivelReposo(s), VERDE);
        relleno(x, 64, w, 240, 12, FONDO);
        borde(x, 64, w, 240, 12, s.medido && s.giros == 63 ? c : BORDE);
        texto(peq, nombreMando(s.tipo), x + 14, 86, BLANCO, false, 240);
        dibujarGirado(s, dx, n == 2 ? 134 : 190, n == 2 ? 1 : 1.7f, c);
        if (!s.vivo) { texto(peq, "Sin datos del sensor", tx, ty + 12, GRIS, false, aw); continue; }
        if (s.medido) {
            fmt(t, sizeof t, "Quieto: %.1f °/s", s.reposo);
            texto(peq, t, tx, ty + 12, BLANCO, false, 170);
            etiqueta(tx + 180, ty - 2, nivelReposo(s), c);
        } else {
            texto(peq, "Quieto: midiendo...", tx, ty + 12, BLANCO, false, aw);
            relleno(tx, ty + 20, 246, 4, 2, BORDE);
            relleno(tx, ty + 20, 246 * SDL_min(1.0f, s.n ? (SDL_GetTicks() - s.desde) / float(QUIETO_MS) : 0), 4, 2, AMBAR);
        }
        static const char *GIROS[] = {"Adelante y atrás", "A los lados", "Sobre la mesa"};
        for (int k = 0; k < 3; k++) {
            float y = ty + 48 + k*24;
            int van = (s.giros >> (k*2)) & 3;
            texto(peq, GIROS[k], tx, y, van == 3 ? BLANCO : GRIS, false, 170);
            for (int q = 0; q < 2; q++) relleno(tx + 180 + q*34, y - 9, 30, 9, 3, van & (1 << q) ? VERDE : BORDE);
        }
    }
    const char *a, *b;
    SDL_Color c = BORDE;
    if (R_FAILED(pGiro.rc)) {
        char k[24];
        codigo(k, sizeof k, pGiro.rc);
        fmt(t, sizeof t, "Código %s", k);
        a = "La consola no dejó usar el giroscopio de este mando."; b = t; c = AMBAR;
    }
    else if (n && !vivos) { a = "Este mando no da datos de movimiento."; b = "Algunos mandos de otras marcas no llevan giroscopio."; c = AMBAR; }
    else if (tarda) { a = "Sigue notando movimiento. ¿Está sobre una mesa firme?"; b = "Si está quieto del todo y no avanza, el sensor puede estar fallando."; c = AMBAR; }
    else if (!medidos) { a = "Déjalo quieto sobre una mesa, sin tocarlo."; b = "La medición empieza sola y dura 3 segundos."; }
    else if (!todos) { a = "Ahora cógelo y gíralo en todas las direcciones."; b = "Se encienden las dos marcas de cada giro cuando el sensor lo nota."; }
    else if (peor == 0) { a = "El giroscopio responde bien en todas las direcciones."; b = "Quieto, no se mueve solo."; c = VERDE; }
    else { a = "Responde a los giros, pero quieto se mueve solo."; b = "Calíbralo en Configuración > Mandos y sensores, sobre una mesa, y repite."; c = colorNivel(peor, VERDE); }
    relleno(60, 318, 560, 54, 10, FONDO);
    borde(60, 318, 560, 54, 10, c);
    disco(78, 334, 4, c);
    texto(peq, a, 92, 338.5f, BLANCO, false, 515);
    texto(peq, b, 92, 358, GRIS, false, 515);
    texto(peq, pGiro.enMano && !esLite ? "Con los Joy-Con unidos se mide un solo sensor. Suéltalos para medir los dos." : "Bien: menos de 1 °/s     Regular: de 1 a 3     Mal: 3 o más. Son valores orientativos.", 340, 391, GRIS, true, 560);
    texto(peq, "A: repetir     B: volver", 340, 414, GRIS, true);
}

static void abrirPrueba(int cual) {  // las seis de aqui
    pruebaAbierta = cual;
    if (cual == PR_BOTONES) pBot = PruebaBotones();
    if (cual == PR_TACTIL) pTac = PruebaTactil();
    if (cual == PR_PIXELES) pPix = PruebaPixeles();
    if (cual == PR_VIBRACION) pVib = PruebaVibracion();
    if (cual == PR_ALTAVOCES) abrirSonido();
    if (cual == PR_GIRO) { pararGiro(); pGiro = PruebaGiro(); }
}
static void cerrarPrueba() {
    if (pruebaAbierta == PR_VIBRACION) pararVibracion();
    if (pruebaAbierta == PR_ALTAVOCES) cerrarSonido();
    if (pruebaAbierta == PR_GIRO) pararGiro();
    if (pruebaAbierta == PR_BOTONES && pBot.vistos) pruebaHecha[PR_BOTONES] = true;
    if (pruebaAbierta == PR_TACTIL && pTac.hechas) pruebaHecha[PR_TACTIL] = true;
    pruebaAbierta = PR_NADA;
}
static void dibujarPruebaAbierta() {
    switch (pruebaAbierta) {
    case PR_BOTONES:   dibujarBotones(); break;
    case PR_TACTIL:    dibujarTactil(); break;
    case PR_PIXELES:   dibujarPixeles(); break;
    case PR_VIBRACION: dibujarVibracion(); break;
    case PR_ALTAVOCES: dibujarAltavoces(); break;
    case PR_GIRO:      dibujarGiro(); break;
    }
}
// --- Menu de pruebas: una tarjeta por prueba ---
static void sitioPrueba(int i, float &x, float &y) {
    x = CASILLAS[i % 4];
    y = i < 4 ? 72 : 216;
}
static void iconoPrueba(int i, float x, float y, SDL_Color c) {
    switch (i) {
    case PR_STICKS: aro(x, y, 20, 1.5f, c, FONDO); aro(x + 4, y - 4, 10, 1.5f, c, mezcla(c)); break;
    case PR_BOTONES: aro(x, y - 13, 7, 1.5f, c, FONDO); aro(x + 13, y, 7, 1.5f, c, mezcla(c)); aro(x, y + 13, 7, 1.5f, c, FONDO); aro(x - 13, y, 7, 1.5f, c, FONDO); break;
    case PR_TACTIL: borde(x - 24, y - 15, 48, 30, 4, c); aro(x + 6, y + 2, 9, 1, c, FONDO); disco(x + 6, y + 2, 4, c); break;
    case PR_PIXELES:
        for (int k = 0; k < 12; k++) relleno(x - 21 + k % 4 * 11, y - 16 + k / 4 * 11, 9, 9, 1, k == 6 ? ROJO : mezcla(c));
        break;
    case PR_VIBRACION:
        borde(x - 8, y - 18, 16, 36, 6, c);
        for (int s = 0; s < 2; s++) { arco(x, y, 17 + s*6, 1, 35, -35, c); arco(x, y, 17 + s*6, 1, 215, 145, c); }
        break;
    case PR_ALTAVOCES:
        linea(x - 18, y - 6, x - 10, y - 6, c); linea(x - 10, y - 6, x, y - 15, c); linea(x, y - 15, x, y + 15, c);
        linea(x, y + 15, x - 10, y + 6, c); linea(x - 10, y + 6, x - 18, y + 6, c); linea(x - 18, y + 6, x - 18, y - 6, c);
        for (int s = 0; s < 2; s++) arco(x + 2, y, 9 + s*7, 1, 45, -45, c);
        break;
    case PR_GIRO:
        borde(x - 7, y - 14, 14, 28, 5, c);
        arco(x, y, 20, 1.5f, 60, -60, c); arco(x, y, 20, 1.5f, 240, 120, c);
        linea(x + 10, y - 17.3f, x + 16, y - 18.5f, c); linea(x + 10, y - 17.3f, x + 11.5f, y - 11, c);
        linea(x - 10, y + 17.3f, x - 16, y + 18.5f, c); linea(x - 10, y + 17.3f, x - 11.5f, y + 11, c);
        break;
    default:
        linea(x - 13, y - 18, x + 6, y - 18, c); linea(x + 6, y - 18, x + 13, y - 10, c); linea(x + 13, y - 10, x + 13, y + 18, c);
        linea(x + 13, y + 18, x - 13, y + 18, c); linea(x - 13, y + 18, x - 13, y - 18, c);
        for (int k = 0; k < 3; k++) relleno(x - 8 + k*6, y - 13, 3, 8, 1, c);
    }
}
static void dibujarPruebas() {
    static const char *NOMBRES[] = {"Sticks", "Botones", "Táctil", "Píxeles", "Vibración", "Altavoces", "Giroscopio", "microSD"};
    static const char *QUE[] = {"drift y recorrido", "que respondan", "toda la pantalla", "puntos muertos", "de cada mando", "cada lado", "movimiento", "errores y velocidad"};
    pruebaHecha[PR_STICKS] = hayDrift;
    pruebaHecha[PR_MICROSD] = hayTest;
    pruebaHecha[PR_GIRO] = hayGiro;
    relleno(40, 10, 600, 420, 14, TARJETA);
    borde(40, 10, 600, 420, 14, BORDE);
    texto(titulo, "Banco de pruebas", 70, 48, BLANCO);
    textoDerecha(peq, "Elige qué quieres probar", 610, 47, GRIS);
    for (int i = 0; i < N_PRUEBAS; i++) {
        float x, y;
        sitioPrueba(i, x, y);
        bool eso = i == selPrueba;
        relleno(x, y, 132, 130, 12, FONDO);
        borde(x, y, 132, 130, 12, eso ? VERDE : BORDE);
        if (eso) marco(x, y, 132, 130, VERDE);
        iconoPrueba(i, x + 66, y + 42, eso ? VERDE : GRIS);
        texto(peq, NOMBRES[i], x + 66, y + 88, BLANCO, true, 116);
        texto(peq, QUE[i], x + 66, y + 105, GRIS, true, 116);
        if (pruebaHecha[i]) texto(peq, "hecha", x + 66, y + 121, VERDE, true);
    }
    texto(peq, "Lo que haya marcado como hecho entra en el informe hasta que cierres ToolNx.", 340, 378, GRIS, true, 560);
    texto(peq, "Cruceta: elegir     A: empezar     B: volver", 340, 414, GRIS, true);
}

// ---------- Preguntas frecuentes ----------
static const struct { const char *pregunta, *respuesta[3]; } PREGUNTAS[] = {
    {"¿Puede dañar mi Switch?",
     {"ToolNx lee datos: no cambia el sistema, la batería ni la velocidad de la consola.",
      "En la microSD solo guarda su historial, sus ajustes y los informes que pidas.",
      "Ningún programa es infalible: ten siempre una copia de tu microSD."}},
    {"¿Me pueden banear por usarla?",
     {"ToolNx no se conecta a internet ni habla con Nintendo.",
      "El riesgo viene de tener la consola con CFW: Nintendo puede banearla por eso.",
      "Nadie puede prometerte que no pasará, uses ToolNx o no."}},
    {"¿Envía mis datos a alguien?",
     {"No. Todo se queda en tu consola y en tu microSD.",
      "El informe es un archivo de texto: tú decides si lo compartes y puedes leerlo antes.",
      "No lleva números de serie, cuentas ni juegos."}},
    {"¿Es seguro conectarla al PC?",
     {"En «Solo ver y copiar» no se puede borrar ni cambiar nada desde el PC.",
      "En «Ver, copiar y cambiar», lo que borres en el PC se borra de verdad.",
      "No quites el cable a media copia: ese archivo quedaría incompleto."}},
    {"¿Por qué no puedo cambiar las carpetas Nintendo y emuMMC?",
     {"La consola las usa mientras está encendida: ahí están los juegos y la emuMMC.",
      "Cambiarlas en ese momento podría estropearlas. Copiarlas al PC sí se puede.",
      "Para cambiarlas, apaga la consola y usa un lector de tarjetas."}},
    {"El PC no ve la consola. ¿Qué hago?",
     {"Mira que el cable sea de datos: algunos solo sirven para cargar.",
      "Prueba otro puerto USB del PC, sin adaptadores ni dock.",
      "Desconecta con A y vuelve a conectar. En Mac hace falta un programa para MTP."}},
    {"¿Son fiables los datos?",
     {"Los da la propia consola y sus chips. Si uno no se puede leer, ToolNx lo dice.",
      "Los mAh los calcula el chip de la batería y es normal que varíen un poco.",
      "«Bien», «regular» y «mal» son valores orientativos de ToolNx, no de Nintendo."}},
    {"¿El test de microSD borra mis archivos?",
     {"No. Escribe un archivo temporal en el espacio libre y lo borra al terminar.",
      "Solo comprueba esa parte de la tarjeta, no toda.",
      "Repetirlo muchas veces seguidas gasta un poco la tarjeta."}},
};
static const int N_PREGUNTAS = sizeof PREGUNTAS / sizeof PREGUNTAS[0];
static int preguntaSel = 0;
static void dibujarPreguntas() {
    relleno(40, 10, 600, 420, 14, TARJETA);
    borde(40, 10, 600, 420, 14, BORDE);
    texto(titulo, "Preguntas frecuentes", 70, 48, BLANCO);
    for (int i = 0; i < N_PREGUNTAS; i++) {
        float y = 64 + i*28;
        bool eso = i == preguntaSel;
        if (eso) { relleno(60, y, 560, 26, 8, BORDE); relleno(60, y + 5, 4, 16, 2, VERDE); }
        texto(peq, PREGUNTAS[i].pregunta, 78, y + 18, eso ? BLANCO : GRIS, false, 526);
    }
    relleno(60, 298, 560, 88, 12, FONDO);
    borde(60, 298, 560, 88, 12, VERDE);
    for (int i = 0; i < 3; i++) texto(peq, PREGUNTAS[preguntaSel].respuesta[i], 78, 323 + i*22, BLANCO, false, 526);
    texto(peq, "Arriba / abajo: elegir     B: volver", 340, 414, GRIS, true);
}

// ---------- Conexion con el PC por USB (MTP) ----------
// La hace libhaze, basada en haze de Atmosphere-NX (GPLv2). La microSD sale en el PC como un dispositivo.
// ToolNx solo hace de puente: aqui se decide que se deja pasar. Los contadores se suben desde el hilo del USB.
static const Result RC_NO_PERMITIDO = MAKERESULT(2, 6390);  // modulo "fs": el PC recibe un error normal y sigue
struct EstadoUsb {
    bool activa = false, escritura = false;
    std::atomic<bool> sesion{false}, moviendo{false}, haciaPC{true};
    std::atomic<u32> copiados{0}, recibidos{0}, borrados{0}, renombrados{0}, rechazados{0}, cortados{0};
    std::atomic<u64> bytes{0}, hecho{0}, total{0};
    std::atomic<u32> ultimo{0};                 // cuando se movio algo por ultima vez
    Result rc = 0;
    char archivo[64] = "";                      // solo se toca con el cerrojo
    Mutex cerrojo = 0;
};
static EstadoUsb usb;
// La emuMMC y los juegos de la consola estan en uso: cambiarlos con el sistema encendido los estropea.
// Se pueden ver y copiar al PC, pero ToolNx no deja cambiarlos nunca.
static bool rutaProtegida(const char *p) {
    static const char *CARPETAS[] = {"emuMMC", "Nintendo"};
    while (*p == '/') p++;
    for (const char *c : CARPETAS) {
        size_t n = strlen(c);
        if (!strncasecmp(p, c, n) && (p[n] == '/' || !p[n])) return true;
    }
    return !*p;  // la raiz entera tampoco se borra ni se renombra
}
static bool cambioPermitido(const char *p) {
    if (usb.escritura && !rutaProtegida(p)) return true;
    usb.rechazados++;
    return false;
}
static void contarSi(Result rc, std::atomic<u32> &c) { if (R_SUCCEEDED(rc)) c++; }
struct PuenteSd final : haze::FileSystemProxyImpl {
    FsFileSystem *fs;
    explicit PuenteSd(FsFileSystem *f) : fs(f) {}
    // El sistema lee FS_MAX_PATH bytes: se copia siempre a un sitio de ese tamaño
    struct Ruta { char t[FS_MAX_PATH] = {}; explicit Ruta(const char *p) { snprintf(t, sizeof t, "%s", p); } operator const char *() const { return t; } };
    const char *GetName() const override { return ""; }
    const char *GetDisplayName() const override { return "microSD (ToolNx)"; }
    Result GetTotalSpace(const char *p, s64 *o) override { return fsFsGetTotalSpace(fs, Ruta(p), o); }
    Result GetFreeSpace(const char *p, s64 *o) override { return fsFsGetFreeSpace(fs, Ruta(p), o); }
    Result GetEntryType(const char *p, FsDirEntryType *o) override { return fsFsGetEntryType(fs, Ruta(p), o); }
    Result CreateFile(const char *p, s64 tam, u32 op) override {
        if (!cambioPermitido(p)) return RC_NO_PERMITIDO;
        usb.total = u64(tam);
        return fsFsCreateFile(fs, Ruta(p), tam, op);
    }
    Result DeleteFile(const char *p) override {
        if (!cambioPermitido(p)) return RC_NO_PERMITIDO;
        Result rc = fsFsDeleteFile(fs, Ruta(p));
        contarSi(rc, usb.borrados);
        return rc;
    }
    Result RenameFile(const char *a, const char *b) override {
        if (!cambioPermitido(a) || !cambioPermitido(b)) return RC_NO_PERMITIDO;
        Result rc = fsFsRenameFile(fs, Ruta(a), Ruta(b));
        contarSi(rc, usb.renombrados);
        return rc;
    }
    Result OpenFile(const char *p, u32 modo, FsFile *o) override {
        if ((modo & (FsOpenMode_Write | FsOpenMode_Append)) && !cambioPermitido(p)) return RC_NO_PERMITIDO;
        return fsFsOpenFile(fs, Ruta(p), modo, o);
    }
    Result GetFileSize(FsFile *f, s64 *o) override { Result rc = fsFileGetSize(f, o); if (R_SUCCEEDED(rc)) usb.total = u64(*o); return rc; }
    Result SetFileSize(FsFile *f, s64 tam) override { if (!usb.escritura) return RC_NO_PERMITIDO; usb.total = u64(tam); return fsFileSetSize(f, tam); }
    Result ReadFile(FsFile *f, s64 pos, void *b, u64 n, u32 op, u64 *l) override { return fsFileRead(f, pos, b, n, op, l); }
    Result WriteFile(FsFile *f, s64 pos, const void *b, u64 n, u32 op) override { return usb.escritura ? fsFileWrite(f, pos, b, n, op) : RC_NO_PERMITIDO; }
    void CloseFile(FsFile *f) override { fsFileClose(f); }
    Result CreateDirectory(const char *p) override { return cambioPermitido(p) ? fsFsCreateDirectory(fs, Ruta(p)) : RC_NO_PERMITIDO; }
    Result DeleteDirectoryRecursively(const char *p) override {
        if (!cambioPermitido(p)) return RC_NO_PERMITIDO;
        Result rc = fsFsDeleteDirectoryRecursively(fs, Ruta(p));
        contarSi(rc, usb.borrados);
        return rc;
    }
    Result RenameDirectory(const char *a, const char *b) override {
        if (!cambioPermitido(a) || !cambioPermitido(b)) return RC_NO_PERMITIDO;
        Result rc = fsFsRenameDirectory(fs, Ruta(a), Ruta(b));
        contarSi(rc, usb.renombrados);
        return rc;
    }
    Result OpenDirectory(const char *p, u32 modo, FsDir *o) override { return fsFsOpenDirectory(fs, Ruta(p), modo, o); }
    Result ReadDirectory(FsDir *d, s64 *n, size_t max, FsDirectoryEntry *b) override { return fsDirRead(d, n, max, b); }
    Result GetDirectoryEntryCount(FsDir *d, s64 *n) override { return fsDirGetEntryCount(d, n); }
    void CloseDirectory(FsDir *d) override { fsDirClose(d); }
};
// Avisos de libhaze. Llegan desde su hilo
static void avisoUsb(const haze::CallbackData *a) {
    usb.ultimo = SDL_GetTicks();
    switch (a->type) {
    case haze::CallbackType_OpenSession: usb.sesion = true; break;
    case haze::CallbackType_CloseSession: usb.sesion = false; usb.moviendo = false; break;
    case haze::CallbackType_ReadBegin:
    case haze::CallbackType_WriteBegin: {
        const char *n = strrchr(a->file.filename, '/');
        mutexLock(&usb.cerrojo);
        n = n ? n + 1 : a->file.filename;
        size_t l = strlen(n);
        if (l >= sizeof usb.archivo) for (l = sizeof usb.archivo - 1; l && (n[l] & 0xC0) == 0x80; ) l--;  // sin letras a medias
        memcpy(usb.archivo, n, l);
        usb.archivo[l] = 0;
        mutexUnlock(&usb.cerrojo);
        usb.haciaPC = a->type == haze::CallbackType_ReadBegin;
        usb.hecho = 0;
        usb.sesion = usb.moviendo = true;
        break;
    }
    case haze::CallbackType_ReadProgress:
    case haze::CallbackType_WriteProgress:
        usb.hecho = u64(a->progress.offset) + u64(a->progress.size);
        usb.bytes += u64(a->progress.size);
        break;
    case haze::CallbackType_ReadEnd:
    case haze::CallbackType_WriteEnd:  // tambien llega si la copia se corta: solo cuenta si paso entero
        usb.moviendo = false;
        if (usb.hecho < usb.total) usb.cortados++;
        else if (a->type == haze::CallbackType_ReadEnd) usb.copiados++;
        else usb.recibidos++;
        break;
    default: break;
    }
}
// Si el PC se corta a media copia no llega el aviso de final: a los 5 segundos sin moverse se da por parada
static bool copiandoUsb() { return usb.activa && usb.moviendo && SDL_GetTicks() - usb.ultimo < 5000; }
static void conectarUsb() {
    if (usb.activa) return;
    usb.sesion = usb.moviendo = false;
    usb.copiados = usb.recibidos = usb.borrados = usb.renombrados = usb.rechazados = usb.cortados = 0;
    usb.bytes = usb.hecho = usb.total = 0;
    // Si otro programa tiene el USB, libhaze se cerraria de golpe: se comprueba antes
    usb.rc = usbDsInitialize();
    if (R_FAILED(usb.rc)) return;
    usbDsExit();
    // Tambien se cerraria sin 40 MB libres para la lista de archivos: se pide algo mas y se devuelve
    void *volatile hueco = malloc(64u << 20);
    if (!hueco) { usb.rc = MAKERESULT(Module_Libnx, LibnxError_OutOfMemory); return; }
    free(hueco);
    FsFileSystem *fs = fsdevGetDeviceFileSystem("sdmc");
    if (!fs) { usb.rc = MAKERESULT(Module_Libnx, LibnxError_NotFound); return; }
    haze::FsEntries e;
    e.push_back(std::make_shared<PuenteSd>(fs));
    if (!haze::Initialize(avisoUsb, 0x2C, 2, e)) { usb.rc = MAKERESULT(Module_Libnx, LibnxError_BadInput); return; }
    usb.activa = true;
    appletSetAutoSleepDisabled(true);
    appletLockExit();  // si cierras ToolNx desde HOME, espera a soltar el USB
}
static void desconectarUsb() {
    if (!usb.activa) return;
    haze::Exit();  // espera a que su hilo termine
    usb.activa = false;
    usb.sesion = usb.moviendo = false;
    FsFileSystem *fs = fsdevGetDeviceFileSystem("sdmc");
    if (fs) fsFsCommit(fs);
    appletSetAutoSleepDisabled(false);
    appletUnlockExit();
}
// libhaze no avisa si se quita el cable: se pregunta a la consola dos veces por segundo
static void vigilarUsb() {
    static u32 antes = 0;
    if (!usb.activa || SDL_GetTicks() - antes < 500) return;
    antes = SDL_GetTicks();
    UsbState e = UsbState_Detached;
    if (R_SUCCEEDED(usbDsGetState(&e)) && e != UsbState_Configured) usb.sesion = false;
}
static void dibujarUsb() {
    vigilarUsb();
    bool copiando = copiandoUsb();
    SDL_Color c = !usb.activa ? BORDE : usb.sesion ? VERDE : AMBAR;
    relleno(40, 10, 600, 420, 14, TARJETA);
    borde(40, 10, 600, 420, 14, c);
    texto(titulo, "Conectar al PC", 70, 48, BLANCO);
    // Consola, cable y PC
    relleno(60, 70, 560, 104, 12, FONDO);
    borde(60, 70, 560, 104, 12, BORDE);
    borde(100, 98, 84, 40, 12, usb.activa ? c : GRIS);
    borde(114, 104, 56, 28, 2, BORDE);
    linea(496, 90, 572, 90, usb.sesion ? c : GRIS); linea(572, 90, 572, 134, usb.sesion ? c : GRIS);
    linea(572, 134, 496, 134, usb.sesion ? c : GRIS); linea(496, 134, 496, 90, usb.sesion ? c : GRIS);
    linea(534, 134, 534, 146, usb.sesion ? c : GRIS); linea(518, 146, 550, 146, usb.sesion ? c : GRIS);
    linea(184, 118, 496, 118, usb.activa ? c : BORDE);
    if (usb.activa) for (int i = 0; i < 3; i++) {  // puntos que van hacia donde va la copia
        float u = SDL_fmodf(segundos() * (copiando ? 0.6f : 0.15f) + i / 3.0f, 1.0f);
        if (copiando && !usb.haciaPC) u = 1 - u;
        if (copiando || (!usb.sesion && i == 0)) disco(188 + u * 304, 118, 4, c);
    }
    texto(peq, !usb.activa ? "Sin conectar" : copiando ? (usb.haciaPC ? "Copiando al PC" : "Copiando a la consola") : usb.sesion ? "Conectada" : "Esperando al PC...", 340, 106, usb.activa ? BLANCO : GRIS, true);
    texto(peq, "Switch", 142, 160, GRIS, true);
    texto(peq, "PC", 534, 162, GRIS, true);
    // Permisos o copia en marcha
    relleno(60, 186, 560, 72, 12, FONDO);
    borde(60, 186, 560, 72, 12, BORDE);
    char t[96];
    if (!usb.activa) {
        texto(peq, "Desde el PC se puede", 78, 218, BLANCO);
        texto(peq, "Se elige antes de conectar.", 78, 238, GRIS);
        for (int i = 0; i < 2; i++) {
            bool si = usb.escritura == (i == 1);
            SDL_Color v = i ? AMBAR : VERDE;
            float x = 268 + i * 172;
            relleno(x, 206, 164, 32, 16, si ? mezcla(v) : TARJETA);
            borde(x, 206, 164, 32, 16, si ? v : BORDE);
            texto(peq, i ? "Ver, copiar y cambiar" : "Solo ver y copiar", x + 82, 226.5f, si ? BLANCO : GRIS, true, 150);
        }
    } else if (copiando) {
        char n[64];
        mutexLock(&usb.cerrojo);
        memcpy(n, usb.archivo, sizeof n);
        mutexUnlock(&usb.cerrojo);
        u64 total = usb.total, hecho = SDL_min(u64(usb.hecho), total);
        texto(peq, n, 78, 212, BLANCO, false, 400);
        snprintf(t, sizeof t, "%.0f / %.0f MB", hecho / 1048576.0, total / 1048576.0);
        textoDerecha(peq, t, 602, 212, GRIS);
        relleno(78, 230, 524, 6, 3, BORDE);
        if (total) relleno(78, 230, 524 * float(double(hecho) / total), 6, 3, c);
    } else {
        fmt(t, sizeof t, "Copiados al PC: %u     Recibidos: %u     Borrados: %u", unsigned(usb.copiados), unsigned(usb.recibidos), unsigned(usb.borrados));
        texto(peq, t, 78, 216, BLANCO, false, 524);
        fmt(t, sizeof t, "Renombrados: %u     Rechazados: %u     Copias cortadas: %u", unsigned(usb.renombrados), unsigned(usb.rechazados), unsigned(usb.cortados));
        texto(peq, t, 78, 238, GRIS, false, 524);
    }
    // Aviso
    const char *a, *b;
    SDL_Color ca = BORDE;
    char m[64];
    if (R_FAILED(usb.rc)) {
        char k[24];
        codigo(k, sizeof k, usb.rc);
        fmt(m, sizeof m, "Código %s", k);
        a = "No se ha podido conectar por USB. Cierra ToolNx y vuelve a abrirlo."; b = m; ca = AMBAR;
    } else if (usb.escritura) {
        a = "Lo que borres o cambies desde el PC se borra o cambia de verdad."; b = "No se puede deshacer. ToolNx solo hace de puente: no borra nada por su cuenta."; ca = AMBAR;
    } else {
        a = "ToolNx solo hace de puente: no borra ni cambia nada."; b = "En este modo tampoco se puede borrar ni cambiar nada desde el PC.";
    }
    relleno(60, 270, 560, 54, 10, FONDO);
    borde(60, 270, 560, 54, 10, ca);
    disco(78, 286, 4, ca);
    texto(peq, a, 92, 290.5f, BLANCO, false, 515);
    texto(peq, b, 92, 310, GRIS, false, 515);
    texto(peq, "Las carpetas Nintendo y emuMMC se pueden copiar al PC, pero nunca cambiar.", 340, 346, GRIS, true, 560);
    texto(peq, copiando ? "No quites el cable ni la microSD hasta que termine." : usb.activa ? "Pulsa A antes de quitar el cable." : "Conecta la consola al PC con un cable USB de datos.", 340, 366, copiando ? AMBAR : GRIS, true, 560);
    texto(peq, copiando ? "Espera a que termine la copia" : usb.activa ? "A: desconectar" : "Izquierda / derecha: permisos     A: conectar     B: volver", 340, 414, GRIS, true, 560);
}

// ---------- Informe para testers ----------
// Un archivo de texto con lo que ToolNx ha leido, para comparar entre consolas. No lleva numeros de serie,
// cuentas, juegos ni nada que identifique a su dueño. Solo se guarda cuando se pide, y ToolNx no lo envia.
struct Informe { bool hecho = false, bien = false; char ruta[96] = ""; };
static Informe informe;
static void escribirLectura(FILE *f, const char *nombre, const Lectura &l, const char *valor) {
    char c[24];
    codigo(c, sizeof c, l.rc);
    if (l.ok) fprintf(f, "%s: %s\n", nombre, valor);
    else fprintf(f, "%s: SIN LECTURA (%s)\n", nombre, c);
}
static bool escribirInforme(FILE *f, const Datos &d, const Memorias &in, const Memorias &sd, const struct tm *t) {
    char v[96];
    fprintf(f, "INFORME DE TOOLNX\nVersion: %s\n", VERSION);
    if (t) fprintf(f, "Fecha: %04d-%02d-%02d %02d:%02d\n", t->tm_year + 1900, t->tm_mon + 1, t->tm_mday, t->tm_hour, t->tm_min);
    else fprintf(f, "Fecha: la consola no la tiene puesta\n");
    fprintf(f, "\n[Consola]\nModelo: %s\nSistema: %s\n", modeloTxt, versiones);
    escribirLectura(f, "Memoria en uso", in.emu_l, in.emuMMC ? "emuMMC" : "sysMMC");
    fprintf(f, "Modo: %s\n", appletGetOperationMode() == AppletOperationMode_Console ? "tele" : "portatil");

    fprintf(f, "\n[Temperatura]\n");
    snprintf(v, sizeof v, "%.0f C", d.soc); escribirLectura(f, "SoC", d.soc_l, v);
    snprintf(v, sizeof v, "%.0f C", d.placa); escribirLectura(f, "Placa", d.placa_l, v);
    if (hayExtremos) fprintf(f, "SoC desde que se abrio: de %.0f a %.0f C\n", socMin, socMax);
    snprintf(v, sizeof v, "%d %% (nivel, no rpm)", d.ventilador); escribirLectura(f, "Ventilador", d.vent_l, v);

    fprintf(f, "\n[Bateria]\n");
    snprintf(v, sizeof v, "%u %%", unsigned(d.carga)); escribirLectura(f, "Carga segun la consola", d.carga_l, v);
    snprintf(v, sizeof v, "%.1f mAh", d.mahAhora); escribirLectura(f, "Chip, ahora", d.chip_l, v);
    snprintf(v, sizeof v, "%.1f mAh", d.mahLleno); escribirLectura(f, "Chip, llena", d.chip_l, v);
    snprintf(v, sizeof v, "%.1f mAh", d.mahFabrica); escribirLectura(f, "Chip, de fabrica", d.chip_l, v);
    snprintf(v, sizeof v, "%.2f %% (%s)", d.saludExacta, d.saludChip ? "chip" : "sistema"); escribirLectura(f, "Salud", d.salud_l, v);
    snprintf(v, sizeof v, "%.2f %%", d.saludSistema); fprintf(f, "Salud segun la consola: %s\n", d.saludSistema > 0 ? v : "SIN LECTURA");
    snprintf(v, sizeof v, "%.1f C", d.tempBat); escribirLectura(f, "Temperatura", d.temp_l, v);
    snprintf(v, sizeof v, "%.3f V", d.voltaje); escribirLectura(f, "Voltaje", d.volt_l, v);
    snprintf(v, sizeof v, "%.0f mA", d.corriente); escribirLectura(f, "Corriente", d.corriente_l, v);
    snprintf(v, sizeof v, "tipo %d", int(d.cargador)); escribirLectura(f, "Cargador", d.carg_l, v);

    fprintf(f, "\n[Memoria interna]\n");
    snprintf(v, sizeof v, "%.2f GB libres de %.2f GB", d.interna.libre / GB, d.interna.total / GB); escribirLectura(f, "Espacio", d.interna.l, v);
    snprintf(v, sizeof v, "A=%d B=%d reserva=%d", in.vidaA, in.vidaB, in.reserva); escribirLectura(f, "Desgaste (registro)", in.vida_l, v);

    fprintf(f, "\n[microSD]\n");
    snprintf(v, sizeof v, "%.2f GB libres de %.2f GB", d.sd.libre / GB, d.sd.total / GB); escribirLectura(f, "Espacio", d.sd.l, v);
    snprintf(v, sizeof v, "%.2f GB", sd.real / GB); escribirLectura(f, "Tarjeta entera", sd.real_l, v);
    snprintf(v, sizeof v, "%d", int(sd.modoSd)); escribirLectura(f, "Modo de conexion", sd.modoSd_l, v);

    fprintf(f, "\n[Prueba de drift]\n");
    if (!hayDrift) fprintf(f, "Sin hacer\n");
    else for (int i = 0; i < 2; i++) {
        const char *n = i ? "Stick derecho" : "Stick izquierdo";
        if (!ultimoDrift.s[i].hay) { fprintf(f, "%s: no conectado\n", n); continue; }
        Resultado r = resultado(ultimoDrift.s[i]);
        fprintf(f, "%s: suelto %d %%, al soltarlo %d %%, temblor %d %%, borde %d %% (-1 es sin medir)\n", n, r.reposo, r.vuelta, r.temblor, r.alcance);
    }
    fprintf(f, "\n[Test de microSD]\n");
    const Test &q = ultimoTest;
    if (!hayTest) fprintf(f, "Sin hacer\n");
    else if (q.paso == T_FALLO) { codigo(v, sizeof v, q.rc); fprintf(f, "%d MB: se paro con un error (%s) en el paso %d\n", q.trozos * 4, v, q.pasoFallo); }
    else fprintf(f, "%d MB: %llu bytes distintos, escritura %.1f MB/s, lectura %.1f MB/s, %.0f lecturas de 4 KB por segundo\n", q.trozos * 4,
                 (unsigned long long)q.bytesMal, mbs(u64(q.trozos) * TROZO, q.usEsc), mbs(u64(q.trozos) * TROZO, q.usLec), PEQUENAS * 1e6 / SDL_max(q.usPeq, u64(1)));

    fprintf(f, "\n[Botones]\n");
    int hechos, total;
    contarBotones(hechos, total);
    if (!pruebaHecha[PR_BOTONES]) fprintf(f, "Sin hacer\n");
    else {
        fprintf(f, "%d de %d. Sin pulsar:", hechos, total);
        for (const Boton &b : BOTONES) if (cuentaBoton(b) && !(pBot.vistos & b.mascara)) fprintf(f, " %s (%s)", b.nombre, b.lado ? "der" : "izq");
        fprintf(f, "%s\n", hechos == total ? " ninguno" : "");
    }
    fprintf(f, "\n[Pantalla tactil]\n");
    if (!pruebaHecha[PR_TACTIL]) fprintf(f, "Sin hacer\n");
    else fprintf(f, "%d de %d casillas, %d dedos a la vez\n", pTac.hechas, TX * TY, pTac.maxDedos);
    fprintf(f, "\n[Pixeles, vibracion y altavoces]\n%s, %s, %s (el resultado lo dice la persona)\n", pruebaHecha[PR_PIXELES] ? "vistos" : "sin hacer",
            pruebaHecha[PR_VIBRACION] ? "probada" : "sin hacer", pruebaHecha[PR_ALTAVOCES] ? "probados" : "sin hacer");

    fprintf(f, "\n[Giroscopio]\n");
    if (!hayGiro) fprintf(f, "Sin hacer\n");
    else for (int i = 0; i < ultimoGiro.n; i++) {
        const SensorGiro &s = ultimoGiro.s[i];
        int g = 0;
        for (int k = 0; k < 6; k++) g += (s.giros >> k) & 1;
        if (s.medido) fprintf(f, "%s: quieto %.2f grados/s, temblor %.2f grados/s, %d de 6 giros\n", nombreMando(s.tipo), s.reposo, s.temblor, g);
        else fprintf(f, "%s: sin medir\n", nombreMando(s.tipo));
    }
    fprintf(f, "\n[Mandos]\n");
    leerMandos();
    if (!nMandos) fprintf(f, "Ninguno con bateria propia\n");
    for (int i = 0; i < nMandos; i++)
        fprintf(f, "%s: bateria %d de 4, %s, %s\n", nombreMando(mandos[i].tipo), mandos[i].nivel, mandos[i].cargando ? "cargando" : mandos[i].enchufado ? "enchufado sin cargar" : "sin cargar",
                mandos[i].unido ? "unido a la consola" : mandos[i].cable ? "por cable" : "sin cable");

    fprintf(f, "\n[Fallos]\n");
    Fallo e[MAX_FALLOS];
    int n = listarFallos(d, e);
    if (!n) fprintf(f, "Ninguno\n");
    for (int i = 0; i < n; i++) { codigo(v, sizeof v, e[i].rc); fprintf(f, "%s: %s\n", e[i].nombre, v); }

    fprintf(f, "\n[Para rellenar a mano, si puedes]\nHekate, Battery: Capacity now ____  Capacity full ____  Capacity (design) ____\n"
               "Hekate, eMMC: Estimated Life A ____  B ____  Reserved Used ____\nPixeles malos ____  Vibracion ____  Altavoces ____\n¿Algo raro? ____\n");
    return !ferror(f);
}
static void guardarInforme(const Servicios &sv, Datos &d) {
    leerSensores(sv, d);
    leerDiscos(sv, d);
    leerVentilador(sv, d);
    leerMemorias(1); Memorias in = mem;
    leerMemorias(3); Memorias sd = mem;
    informe = Informe();
    informe.hecho = true;
    struct tm t;
    time_t ahora = time(nullptr);
    bool fecha = hoy() && localtime_r(&ahora, &t);
    if (fecha) snprintf(informe.ruta, sizeof informe.ruta, "/switch/ToolNx/informe_%04d-%02d-%02d_%02d-%02d-%02d.txt",
                        (t.tm_year + 1900) % 10000, (t.tm_mon + 1) % 100, t.tm_mday % 100, t.tm_hour % 100, t.tm_min % 100, t.tm_sec % 100);
    else snprintf(informe.ruta, sizeof informe.ruta, "/switch/ToolNx/informe_sin_fecha.txt");
    mkdir("sdmc:/switch", 0777);
    mkdir("sdmc:/switch/ToolNx", 0777);
    char ruta[112];
    snprintf(ruta, sizeof ruta, "sdmc:%s", informe.ruta);
    FILE *f = fopen(ruta, "w");
    informe.bien = f && escribirInforme(f, d, in, sd, fecha ? &t : nullptr);
    if (f && fclose(f) != 0) informe.bien = false;
    if (f && !informe.bien) remove(ruta);  // mejor ninguno que uno a medias
}
static void dibujarInforme(const Datos &d) {
    const bool bien = informe.hecho && informe.bien, mal = informe.hecho && !informe.bien;
    relleno(40, 10, 600, 420, 14, TARJETA);
    borde(40, 10, 600, 420, 14, bien ? VERDE : mal ? ROJO : BORDE);
    texto(titulo, "Informe", 70, 48, BLANCO);
    textoDerecha(peq, "para comparar con otras consolas", 610, 47, GRIS);
    Fallo e[MAX_FALLOS];
    int n = listarFallos(d, e);
    char t[48];
    fmt(t, sizeof t, n == 1 ? "%d fallo" : "%d fallos", n);
    bool hw = pruebaHecha[PR_BOTONES] && pruebaHecha[PR_TACTIL];
    // Lo que lleva
    relleno(60, 68, 274, 214, 12, FONDO);
    borde(60, 68, 274, 214, 12, BORDE);
    texto(peq, "Qué lleva", 74, 90, VERDE);
    const struct { const char *nombre, *estado; int nivel; } FILAS[] = {
        {"Modelo, firmware y Atmosphère", "", 0}, {"Temperatura y ventilador", "", 0}, {"Batería", "", 0}, {"Memoria interna y microSD", "", 0},
        {"Prueba de drift", hayDrift ? "hecha" : "sin hacer", hayDrift ? 0 : -1},
        {"Test de microSD", hayTest ? "hecho" : "sin hacer", hayTest ? 0 : -1},
        {"Pruebas de botones y pantalla", hw ? "hechas" : "sin hacer", hw ? 0 : -1},
        {"Lecturas que fallan", n ? t : "ninguna", n ? 1 : 0},
    };
    for (int i = 0; i < 8; i++) {
        float y = 113 + i * 22;
        disco(80, y - 4, 4, colorNivel(FILAS[i].nivel, VERDE));
        texto(peq, FILAS[i].nombre, 94, y, FILAS[i].nivel < 0 ? GRIS : BLANCO, false, 170);
        textoDerecha(peq, FILAS[i].estado, 320, y, GRIS);
    }
    // Lo que no lleva
    relleno(346, 68, 274, 214, 12, FONDO);
    borde(346, 68, 274, 214, 12, BORDE);
    texto(peq, "Qué no lleva", 360, 90, VERDE);
    static const char *NO[] = {"Números de serie", "Tu cuenta ni tu nombre", "Tus juegos o partidas", "Datos de tu red"};
    for (int i = 0; i < 4; i++) {
        float y = 115 + i * 25;
        linea(362, y - 8, 370, y, GRIS); linea(370, y - 8, 362, y, GRIS);
        texto(peq, NO[i], 380, y, BLANCO, false, 226);
    }
    linea(360, 212, 606, 212, BORDE);
    texto(peq, "ToolNx no lo envía a nadie: es un archivo", 360, 234, GRIS, false, 246);
    texto(peq, "de texto en tu microSD. Puedes leerlo", 360, 251, GRIS, false, 246);
    texto(peq, "antes de compartirlo.", 360, 268, GRIS, false, 246);
    SDL_Color c = bien ? VERDE : mal ? ROJO : BORDE;
    relleno(60, 296, 560, 54, 10, FONDO);
    borde(60, 296, 560, 54, 10, c);
    disco(78, 312, 4, c);
    texto(peq, bien ? "Informe guardado en la microSD:" : mal ? "No se ha podido guardar el informe." : "Para que sea más útil, pasa antes por el Banco de pruebas.", 92, 316.5f, BLANCO, false, 515);
    texto(peq, bien ? informe.ruta : mal ? "Mira si la microSD está llena o protegida." : "Hazlos sin cerrar ToolNx, para que entren en el informe.", 92, 336, GRIS, false, 515);
    texto(peq, bien ? "Puedes pasarlo al PC o al móvil y enviarlo a quien te lo haya pedido." : "Se guarda en la carpeta /switch/ToolNx.", 340, 376, GRIS, true, 560);
    texto(peq, informe.hecho ? "A: guardar otro     B: volver" : "A: guardar informe     B: volver", 340, 414, GRIS, true);
}

// ---------- Ventana de ajustes ----------
static void dibujarAjustes() {
    relleno(40, 10, 600, 420, 14, TARJETA);
    borde(40, 10, 600, 420, 14, BORDE);
    texto(titulo, "Ajustes", 70, 48, BLANCO);
    const struct { const char *nombre, *que, *a, *b; bool segundo; } FILAS[] = {
        {"Idioma", "Solo cambia los textos de ToolNx.", "Español", "English", ingles},
        {"Temperatura", "En qué unidad se ven el SoC, la placa y la batería.", "°C", "°F", fahrenheit},
    };
    for (int i = 0; i < 2; i++) {
        float y = 74 + i * 92;
        relleno(60, y, 560, 80, 12, FONDO);
        borde(60, y, 560, 80, 12, i == filaAjustes ? BLANCO : BORDE);
        texto(peq, FILAS[i].nombre, 78, y + 36, BLANCO);
        texto(peq, FILAS[i].que, 78, y + 56, GRIS, false, 320);
        for (int j = 0; j < 2; j++) {
            bool si = FILAS[i].segundo == (j == 1);
            float x = 416 + j * 96;
            relleno(x, y + 24, 88, 32, 16, si ? mezcla(VERDE) : TARJETA);
            borde(x, y + 24, 88, 32, 16, si ? VERDE : BORDE);
            texto(peq, j ? FILAS[i].b : FILAS[i].a, x + 44, y + 44.5f, si ? BLANCO : GRIS, true, 76);
        }
    }
    SDL_Color c = ajustesMal ? AMBAR : BORDE;
    relleno(60, 296, 560, 54, 10, FONDO);
    borde(60, 296, 560, 54, 10, c);
    disco(78, 312, 4, c);
    texto(peq, ajustesMal ? "No se han podido guardar los ajustes en la microSD." : "Se guardan en la microSD y solo afectan a ToolNx.", 92, 316.5f, BLANCO, false, 515);
    texto(peq, ajustesMal ? "Valen hasta que cierres ToolNx." : "No cambian la configuración de la consola.", 92, 336, GRIS, false, 515);
    texto(peq, "Cruceta: elegir     A: cambiar     B: volver", 340, 414, GRIS, true);
}

static void dibujarMenu(const Menu &m, const Datos &d) {
    oscurecer();
    if (m.acerca) { dibujarAcerca(); return; }
    if (m.fallos) { dibujarFallos(d); return; }
    if (m.drift) { dibujarDrift(); return; }
    if (m.historial) { dibujarHistorial(); return; }
    if (m.test) { dibujarTest(); return; }
    if (m.usb) { dibujarUsb(); return; }
    if (m.preguntas) { dibujarPreguntas(); return; }
    if (m.mandos) { dibujarMandos(); return; }
    if (m.pruebas) { if (pruebaAbierta == PR_NADA) dibujarPruebas(); else dibujarPruebaAbierta(); return; }
    if (m.informe) { dibujarInforme(d); return; }
    if (m.ajustes) { dibujarAjustes(); return; }
    deslizar += (1 - deslizar) * 0.25f;
    float dx = -227 * (1 - deslizar);
    relleno(-87 + dx, -20, 227, 480, 0, TARJETA);
    linea(140 + dx, -20, 140 + dx, 460, BORDE);
    texto(grande, "ToolNx", -60 + dx, 43, BLANCO);
    Fallo f[MAX_FALLOS];
    int nFallos = listarFallos(d, f);
    for (int i = 0; i < N_OPCIONES; i++) {
        int o = ORDEN[i];
        bool llevada = arrastre.moviendo && i == m.op;
        static float sitio[N_OPCIONES];  // donde se ve cada una: las demas se apartan poco a poco
        float destino = llevada ? SDL_clamp((arrastre.y - 30) / 1.5f - PASO_MENU/2, INI_MENU, INI_MENU + (N_OPCIONES - 1)*PASO_MENU) : INI_MENU + i*PASO_MENU;
        sitio[o] = llevada || deslizar < 0.5f || std::fabs(destino - sitio[o]) < 0.5f ? destino : sitio[o] + (destino - sitio[o]) * 0.35f;
        float y = sitio[o];
        if (i == m.op) { relleno(-72 + dx, y + 1, 196, 30, 8, BORDE); relleno(-72 + dx, y + 7, 4, 18, 2, VERDE); if (llevada) borde(-72 + dx, y + 1, 196, 30, 8, VERDE); }
        texto(peq, OPCIONES[o], -56 + dx, y + 20.5f, BLANCO);
        if (o == OP_FALLOS) {  // cuantos hay, en ambar si alguno
            char c[16];
            fmt(c, sizeof c, "%d", nFallos);
            textoDerecha(peq, nFallos ? c : "ninguno", 112 + dx, y + 20.5f, nFallos ? AMBAR : GRIS);
        }
    }
    texto(peq, ordenOriginal() ? "A: elegir     B: cerrar" : "A: elegir   B: cerrar   Y: orden original", -56 + dx, 428, GRIS, false, 184);
    texto(peq, "Arrastra o X + cruceta: mover", -56 + dx, 446, GRIS, false, 184);
}

// Todo lo que no se mueve. Solo se vuelve a dibujar si cambia un dato o la pieza elegida.
static void dibujarFondo(const Datos &d, int sel) {
    color(FONDO);
    SDL_RenderClear(ren);

    // Consola transparente. V1 y V2 son iguales por fuera; la Lite es de una pieza y con cruceta,
    // y la OLED tiene la pantalla mas grande
    linea(196,130,484,130,GRIS); linea(196,310,484,310,GRIS);
    if (!esLite) { linea(196,130,196,310,GRIS); linea(484,130,484,310,GRIS); }  // union con los Joy-Con
    linea(196,130,170,130,GRIS); curva(170,130,130,130,130,170,GRIS); linea(130,170,130,270,GRIS);
    curva(130,270,130,310,170,310,GRIS); linea(170,310,196,310,GRIS);
    linea(484,130,510,130,GRIS); curva(510,130,550,130,550,170,GRIS); linea(550,170,550,270,GRIS);
    curva(550,270,550,310,510,310,GRIS); linea(510,310,484,310,GRIS);
    const float m = esOled ? 5 : 0, pa = 206 - m, pb = 474 + m, pc = 140 - m, pd = 300 + m;  // pantalla
    for (float x = pa; x < pb; x += 7) { linea(x,pc,x+2,pc,BORDE); linea(x,pd,x+2,pd,BORDE); }
    for (float y = pc; y < pd; y += 7) { linea(pa,y,pa,y+2,BORDE); linea(pb,y,pb,y+2,BORDE); }
    circulo(163,175,14,GRIS); circulo(163,175,8,GRIS); circulo(517,245,14,GRIS); circulo(517,245,8,GRIS);
    static const float bx[] = {0,14,0,-14}, by[] = {-14,0,14,0};
    for (int i = 0; i < 4; i++) {
        if (!esLite) circulo(163+bx[i], 236+by[i], 5, GRIS);
        circulo(517+bx[i], 184+by[i], 5, GRIS);
    }
    if (esLite) {  // cruceta
        static const float qx[] = {-5,5,5,18,18,5,5,-5,-5,-18,-18,-5}, qy[] = {-18,-18,-5,-5,5,5,18,18,5,5,-5,-5};
        for (int i = 0; i < 12; i++) linea(163+qx[i], 236+qy[i], 163+qx[(i+1)%12], 236+qy[(i+1)%12], GRIS);
    }
    circulo(240,178,27,GRIS); circulo(240,178,7,GRIS);  // ventilador (quieto)
    for (int i = 0; i < 8; i++) {
        float a = i * float(M_PI) / 4;
        linea(240+7*SDL_cosf(a), 178+7*SDL_sinf(a), 240+27*SDL_cosf(a), 178+27*SDL_sinf(a), GRIS);
    }
    linea(300,165,282,165,BORDE); curva(282,165,270,165,265,170,BORDE);  // disipador

    SDL_Color cSoc = colorNivel(nivel(d, 0), colorBien(0)), cInterna = colorNivel(nivel(d, 1), colorBien(1));
    SDL_Color cSalud = colorNivel(nivel(d, 2), colorBien(2)), cSd = colorNivel(nivel(d, 3), colorBien(3));

    pieza(300,150,40,40, cSoc, "SoC");
    pieza(375,154,52,32, cInterna, "eMMC");
    pieza(262,214,150,76, cSalud, "Batería");
    pieza(438,264,32,28, cSd, "SD");

    conector(320,150, 112, 120,88, sel == 0 ? cSoc : GRIS);
    conector(401,154, 112, 560,88, sel == 1 ? cInterna : GRIS);
    conector(300,290, 330, 120,352, sel == 2 ? cSalud : GRIS);
    conector(454,292, 330, 560,352, sel == 3 ? cSd : GRIS);

    char v[48], p[64];
    if (d.soc_l.ok) {
        escribirGrados(v, sizeof v, d.soc, 0);
        char g[16];
        escribirGrados(g, sizeof g, d.placa, 0);
        if (d.placa_l.ok) fmt(p, sizeof p, "Placa: %s", g);
        else fmt(p, sizeof p, "Placa: sin lectura");
        panel(0, sel == 0, "Temperatura del SoC", v, p, cSoc);
    } else panelError(0, sel == 0, "Temperatura del SoC", d.soc_l.rc, cSoc);
    panelDisco(1, sel == 1, "Memoria interna", d.interna, cInterna);
    if (d.salud_l.ok) {
        fmt(v, sizeof v, "%.0f %%", d.salud);
        if (d.carga_l.ok) fmt(p, sizeof p, "Carga actual: %u %%", d.carga);
        else fmt(p, sizeof p, "Carga: sin lectura");
        panel(2, sel == 2, d.saludChip ? "Salud de la batería" : "Salud según el sistema", v, p, cSalud);
    } else panelError(2, sel == 2, "Salud de la batería", d.salud_l.rc, cSalud);
    panelDisco(3, sel == 3, "microSD", d.sd, cSd);

    texto(grande, "ToolNx", 340, 36, BLANCO, true);
    texto(peq, VERSION, 340, 56, GRIS, true);
    // En dos lineas para que no se acerquen a los paneles de los lados
    texto(peq, modeloTxt, 340, 77, GRIS, true, 200);
    texto(peq, versiones, 340, 95, GRIS, true, 200);
    // En dos lineas: en una sola no cabe entre los paneles de abajo con la fuente de la Switch
    texto(peq, "Cruceta: elegir   A: info", 340, 396, GRIS, true);
    texto(peq, "-: menú   +: salir", 340, 416, GRIS, true);
    texto(peq, "by kraon", 686, 428, GRIS);
    botonMenu(sel == 4);
}

// Lo unico que se mueve en la pantalla principal: el marco y el punto de luz de la pieza elegida
static void dibujarAnimado(const Datos &d, int sel) {
    if (sel < 0 || sel > 3) return;
    SDL_Color c = colorNivel(nivel(d, sel), colorBien(sel));
    if (sel == 0) marco(300,150,40,40, c);
    if (sel == 1) marco(375,154,52,32, c);
    if (sel == 2) marco(262,214,150,76, c);
    if (sel == 3) marco(438,264,32,28, c);
    // El punto pasa por debajo de los paneles: se recorta a la franja que queda entre ellos
    const SDL_Rect franja = { 0, 326, 2560, 788 };
    SDL_RenderSetClipRect(ren, &franja);
    if (sel == 0) pulso(320,150, 112, 120,88, c);
    if (sel == 1) pulso(401,154, 112, 560,88, c);
    if (sel == 2) pulso(300,290, 330, 120,352, c);
    if (sel == 3) pulso(454,292, 330, 560,352, c);
    SDL_RenderSetClipRect(ren, nullptr);
}

// Lienzos al doble de tamaño: "fondo" guarda lo que no se mueve y en "lienzo" se monta el fotograma.
// Si la consola no pudo crear alguno, se dibuja sin el: se ve igual, con los bordes menos suaves.
static SDL_Texture *fondo, *lienzo;
static bool rehacerFondo = true;
static SDL_Texture *crearLienzo() {
    SDL_Texture *t = SDL_CreateTexture(ren, SDL_PIXELFORMAT_ARGB8888, SDL_TEXTUREACCESS_TARGET, 2560, 1440);
    if (t) SDL_SetTextureBlendMode(t, SDL_BLENDMODE_NONE);
    return t;
}
static void mostrar(const Datos &d, int sel, const Menu &m, int info) {
    if (fondo && rehacerFondo) {
        if (SDL_SetRenderTarget(ren, fondo) == 0) { dibujarFondo(d, sel); rehacerFondo = false; }
        else { SDL_DestroyTexture(fondo); fondo = nullptr; }
    }
    if (lienzo && SDL_SetRenderTarget(ren, lienzo) != 0) { SDL_DestroyTexture(lienzo); lienzo = nullptr; }
    if (!lienzo) {
        SDL_SetRenderTarget(ren, nullptr);
        SDL_RenderSetScale(ren, 0.5f, 0.5f);
    }
    if (fondo) SDL_RenderCopy(ren, fondo, nullptr, nullptr);
    else dibujarFondo(d, sel);
    dibujarAnimado(d, sel);
    if (info >= 0) dibujarInfo(d, info);
    else if (m.abierto) dibujarMenu(m, d);
    if (!m.abierto) deslizar = 0;
    if (lienzo) {
        SDL_SetRenderTarget(ren, nullptr);
        SDL_RenderCopy(ren, lienzo, nullptr, nullptr);
    }
    SDL_RenderPresent(ren);
}

// Que hay bajo el dedo: 0-3 pieza o panel, 4 boton de menu, -1 nada
static int tocado(float x, float y) {
    float ux = (x - 130) / 1.5f, uy = (y - 30) / 1.5f;  // de pixeles de pantalla a medidas del boceto
    auto dentro = [&](float rx, float ry, float w, float h) {
        return ux >= rx - 6 && ux <= rx + w + 6 && uy >= ry - 6 && uy <= ry + h + 6;
    };
    if (dentro(-50, 31, 37, 37)) return 4;
    if (dentro(300, 150, 40, 40)) return 0;
    if (dentro(375, 154, 52, 32)) return 1;
    if (dentro(262, 214, 150, 76)) return 2;
    if (dentro(438, 264, 32, 28)) return 3;
    for (int i = 0; i < 4; i++)
        if (dentro((i % 2) ? 460 : 20, (i < 2) ? 12 : 352, 200, 76)) return i;
    return -1;
}

// Si no se puede arrancar la pantalla o la letra del sistema, se avisa con la consola de texto
static void avisoArranque(bool pantalla) {
    consoleInit(nullptr);
    PadState p;
    padInitializeDefault(&p);
    printf(tr("\n\n  ToolNx no ha podido %s.\n\n  Pulsa + para salir.\n"),
           tr(pantalla ? "cargar la letra del sistema" : "iniciar la pantalla"));
    while (appletMainLoop()) {
        padUpdate(&p);
        if (padGetButtonsDown(&p) & HidNpadButton_Plus) break;
        consoleUpdate(nullptr);
    }
    consoleExit(nullptr);
}

int main(int, char **) {
    Servicios sv;
    sv.psm = psmInitialize();
    sv.ts = tsInitialize();
    sv.ns = nsInitialize();
    sv.i2c = i2cInitialize();
    sv.fan = fanInitialize();
    leerSistema();
    leerAjustes();
    bool plOk = R_SUCCEEDED(plInitialize(PlServiceType_User));

    SDL_SetHint(SDL_HINT_RENDER_SCALE_QUALITY, "1");
    SDL_Window *win = nullptr;
    if (SDL_Init(SDL_INIT_VIDEO) == 0) win = SDL_CreateWindow("ToolNx", 0, 0, 1280, 720, SDL_WINDOW_SHOWN);
    if (win) ren = SDL_CreateRenderer(win, -1, SDL_RENDERER_ACCELERATED | SDL_RENDERER_PRESENTVSYNC | SDL_RENDERER_TARGETTEXTURE);
    bool pantalla = ren != nullptr, ttf = TTF_Init() == 0;
    if (pantalla) { lienzo = crearLienzo(); fondo = crearLienzo(); }

    PlFontData fd;
    if (ttf && plOk && R_SUCCEEDED(plGetSharedFontByType(&fd, PlSharedFontType_Standard))) {
        grande = TTF_OpenFontRW(SDL_RWFromConstMem(fd.address, fd.size), 1, 66);
        peq = TTF_OpenFontRW(SDL_RWFromConstMem(fd.address, fd.size), 1, 35);
        titulo = TTF_OpenFontRW(SDL_RWFromConstMem(fd.address, fd.size), 1, 44);
    }
    bool listo = pantalla && grande && peq && titulo;

    padConfigureInput(1, HidNpadStyleSet_NpadStandard);
    PadState pad;
    padInitializeDefault(&pad);

    Datos d;
    leerSensores(sv, d);
    leerDiscos(sv, d);
    anotarTemp(d);
    if (listo) registrarHoy(d);
    limpiarTest();  // por si la ultima vez se corto a medias
    u32 ultima = SDL_GetTicks(), ultimaDiscos = ultima;
    int sel = 2, selDibujada = sel;
    bool salir = false;
    Menu menu;
    int infoAntes = -1;
    int info = -1;                          // componente con la ventana de explicacion abierta
    int ultimoToque = -1; u32 momentoToque = 0;  // para detectar el doble toque

    while (listo && !salir && appletMainLoop()) {
        padUpdate(&pad);
        u64 k = padGetButtonsDown(&pad);
        bool conBotones = pruebaAbierta == PR_BOTONES;  // ahi + y - tambien se prueban
        // Con el USB conectado hay que desconectar antes de salir
        if ((k & HidNpadButton_Plus) && !conBotones && !usb.activa) break;
        int empezar = PR_NADA;  // prueba elegida en este fotograma
        int elegido = -1;  // opcion del menu activada en este fotograma
        if ((k & HidNpadButton_Minus) && !conBotones && !usb.activa) { info = -1; menu.abierto = !menu.abierto; menu.op = 0; menu.acerca = menu.fallos = menu.drift = menu.historial = menu.test = menu.informe = menu.ajustes = menu.pruebas = menu.usb = menu.preguntas = menu.mandos = false; cancelarTest(); cerrarPrueba(); }
        else if (info >= 0) {
            if (k & (HidNpadButton_A | HidNpadButton_B)) info = -1;
        } else if (menu.acerca || menu.fallos) {
            if (k & (HidNpadButton_A | HidNpadButton_B)) menu.acerca = menu.fallos = false;
        } else if (menu.drift) {  // aqui los sticks no mueven el menu: solo cuentan A y B
            if (k & HidNpadButton_B) menu.drift = false;
            else if (k & HidNpadButton_A) avanzarPrueba();
        } else if (menu.test) {
            bool marcha = testEnMarcha();
            if (k & HidNpadButton_B) { if (marcha) cancelarTest(); else menu.test = false; }
            else if ((k & HidNpadButton_A) && !marcha) empezarTest(d);
            else if (test.paso == T_LISTO) {
                if (k & HidNpadButton_AnyLeft) tamTest = (tamTest + 2) % 3;
                if (k & HidNpadButton_AnyRight) tamTest = (tamTest + 1) % 3;
            }
        } else if (menu.mandos) {
            if (k & (HidNpadButton_A | HidNpadButton_B)) menu.mandos = false;
        } else if (menu.preguntas) {
            if (k & HidNpadButton_B) menu.preguntas = false;
            else if (k & HidNpadButton_AnyUp) preguntaSel = (preguntaSel + N_PREGUNTAS - 1) % N_PREGUNTAS;
            else if (k & (HidNpadButton_AnyDown | HidNpadButton_A)) preguntaSel = (preguntaSel + 1) % N_PREGUNTAS;
        } else if (menu.usb) {
            if (usb.activa) {
                if ((k & HidNpadButton_A) && !copiandoUsb()) desconectarUsb();
            } else {
                if (k & HidNpadButton_AnyLeft) usb.escritura = false;
                if (k & HidNpadButton_AnyRight) usb.escritura = true;
                if (k & HidNpadButton_A) conectarUsb();
                else if (k & HidNpadButton_B) menu.usb = false;
            }
        } else if (menu.pruebas) {
            bool izq = k & HidNpadButton_AnyLeft, der = k & HidNpadButton_AnyRight;
            switch (pruebaAbierta) {
            case PR_NADA:
                if (izq) selPrueba = (selPrueba + N_PRUEBAS - 1) % N_PRUEBAS;
                if (der) selPrueba = (selPrueba + 1) % N_PRUEBAS;
                if (k & (HidNpadButton_AnyUp | HidNpadButton_AnyDown)) selPrueba ^= 4;
                if (k & HidNpadButton_A) empezar = selPrueba;
                else if (k & HidNpadButton_B) menu.pruebas = false;
                break;
            case PR_BOTONES: break;  // sale al mantener B
            case PR_TACTIL:
                if (k & HidNpadButton_A) pTac = PruebaTactil();
                if (k & HidNpadButton_B) cerrarPrueba();
                break;
            case PR_PIXELES:
                if ((k & HidNpadButton_A) || der) cambiarColor(1);
                else if (izq) cambiarColor(-1);
                if (k & HidNpadButton_B) cerrarPrueba();
                break;
            case PR_GIRO:
                if (k & HidNpadButton_A) { pararGiro(); pGiro = PruebaGiro(); }
                if (k & HidNpadButton_B) cerrarPrueba();
                break;
            case PR_VIBRACION:
                if (der) pVib.fuerza = SDL_min(pVib.fuerza + 1, 2);
                if (izq) pVib.fuerza = SDL_max(pVib.fuerza - 1, 0);
                if ((izq || der) && (pVib.izq || pVib.der)) mandarVibracion(pVib.izq, pVib.der);
                if (k & HidNpadButton_B) cerrarPrueba();
                break;
            case PR_ALTAVOCES:
                if (k & HidNpadButton_L) sonar(S_IZQ);
                else if (k & HidNpadButton_R) sonar(S_DER);
                else if (k & HidNpadButton_A) sonar(S_AMBOS);
                else if (k & HidNpadButton_X) sonar(S_BARRIDO);
                if (k & HidNpadButton_B) cerrarPrueba();
                break;
            }
        } else if (menu.ajustes) {
            if (k & HidNpadButton_B) menu.ajustes = false;
            if (k & (HidNpadButton_AnyUp | HidNpadButton_AnyDown)) filaAjustes ^= 1;
            if (k & (HidNpadButton_A | HidNpadButton_AnyLeft | HidNpadButton_AnyRight)) {
                (filaAjustes ? fahrenheit : ingles) ^= true;
                guardarAjustes();
                rehacerFondo = true;
            }
        } else if (menu.informe) {
            if (k & HidNpadButton_B) menu.informe = false;
            else if (k & HidNpadButton_A) guardarInforme(sv, d);
        } else if (menu.historial) {
            if (k & (HidNpadButton_A | HidNpadButton_B)) menu.historial = false;
            if (k & HidNpadButton_AnyLeft) periodo = (periodo + 2) % 3;
            if (k & HidNpadButton_AnyRight) periodo = (periodo + 1) % 3;
        } else if (menu.abierto) {
            if (arrastre.activo) {}  // con el dedo encima, los botones esperan
            else if (padGetButtons(&pad) & HidNpadButton_X) {  // con X mantenida se mueve la opcion
                int a = menu.op + (k & HidNpadButton_AnyUp ? -1 : 0) + (k & HidNpadButton_AnyDown ? 1 : 0);
                if (a != menu.op && a >= 0 && a < N_OPCIONES) { moverOpcion(menu.op, a); menu.op = a; }
            } else {
                if (k & HidNpadButton_AnyUp) menu.op = (menu.op + N_OPCIONES - 1) % N_OPCIONES;
                if (k & HidNpadButton_AnyDown) menu.op = (menu.op + 1) % N_OPCIONES;
                if ((k & HidNpadButton_Y) && !ordenOriginal()) {
                    int o = ORDEN[menu.op];
                    for (int i = 0; i < N_OPCIONES; i++) ORDEN[i] = i;
                    menu.op = o;
                    ordenCambiado = true;
                }
                if (k & HidNpadButton_A) elegido = ORDEN[menu.op];
                if (k & HidNpadButton_B) menu.abierto = false;
            }
        } else if (sel == 4) {  // boton de menu
            if (k & HidNpadButton_A) { menu.abierto = true; menu.op = 0; menu.acerca = menu.fallos = false; }
            if (k & HidNpadButton_AnyRight) sel = 0;
        } else {
            if (k & HidNpadButton_A) info = sel;
            else if ((k & HidNpadButton_AnyLeft) && sel == 0) sel = 4;
            else {
                if (k & (HidNpadButton_AnyLeft | HidNpadButton_AnyRight)) sel ^= 1;
                if (k & (HidNpadButton_AnyUp | HidNpadButton_AnyDown)) sel ^= 2;
            }
        }

        SDL_Event e;
        while (SDL_PollEvent(&e)) {
            // SDL tambien lee los avisos del sistema: si el de "cerrar" le llega a el, nos lo pasa asi
            if (e.type == SDL_QUIT) salir = true;
            // La grafica ha perdido los lienzos o todo lo guardado: se vuelve a crear
            if (e.type == SDL_RENDER_TARGETS_RESET || e.type == SDL_RENDER_DEVICE_RESET) { vaciarTextos(); rehacerFondo = true; }
            if (arrastre.activo && (e.type == SDL_FINGERMOTION || e.type == SDL_FINGERUP) && e.tfinger.fingerId == arrastre.dedo) {
                arrastre.y = e.tfinger.y * 720;
                if (SDL_fabsf(arrastre.y - arrastre.y0) > 14) arrastre.moviendo = true;
                int f = filaMenu(arrastre.y);
                if (arrastre.moviendo && f >= 0 && f != menu.op) { moverOpcion(menu.op, f); menu.op = f; }
                if (e.type == SDL_FINGERUP) {
                    if (!arrastre.moviendo) elegido = ORDEN[menu.op];
                    arrastre = Arrastre();
                }
            }
            if (e.type != SDL_FINGERDOWN) continue;
            if (arrastre.moviendo) continue;  // otro dedo no estorba mientras se mueve una opcion
            float x = e.tfinger.x * 1280, y = e.tfinger.y * 720;
            if (info >= 0) {
                info = -1;  // un toque cierra la explicacion
                ultimoToque = -1;
            } else if (menu.acerca || menu.fallos) {
                menu.acerca = menu.fallos = false;  // un toque vuelve al menu
            } else if (menu.drift) {
                // Solo cuenta la linea de abajo, para que un roce no corte la prueba
                if (y > 620 && x > 640) menu.drift = false;
                else if (y > 620) avanzarPrueba();
            } else if (menu.test) {
                float ux = (x - 130) / 1.5f, uy = (y - 30) / 1.5f;
                bool marcha = testEnMarcha();
                if (test.paso == T_LISTO && uy > 20 && uy < 66 && ux > 388 && ux < 622) tamTest = SDL_clamp(int((ux - 389) / 78), 0, 2);
                else if (y > 620 && marcha) cancelarTest();
                else if (y > 620 && x > 640) menu.test = false;
                else if (y > 620) empezarTest(d);
            } else if (menu.mandos) {
                menu.mandos = false;
            } else if (menu.preguntas) {
                float ux = (x - 130) / 1.5f, uy = (y - 30) / 1.5f;
                if (ux >= 60 && ux <= 620 && uy >= 64 && uy < 64 + N_PREGUNTAS*28) preguntaSel = int((uy - 64) / 28);
                else if (y > 620) menu.preguntas = false;
            } else if (menu.usb) {
                // Conectar y desconectar solo con botones, para que un roce no corte nada
                float ux = (x - 130) / 1.5f, uy = (y - 30) / 1.5f;
                if (!usb.activa && uy > 200 && uy < 244 && ux > 266 && ux < 606) usb.escritura = ux > 436;
                else if (!usb.activa && y > 620) menu.usb = false;
            } else if (menu.pruebas) {
                float ux = (x - 130) / 1.5f, uy = (y - 30) / 1.5f;
                if (pruebaAbierta == PR_NADA) {
                    for (int i = 0; i < N_PRUEBAS; i++) {
                        float px, py;
                        sitioPrueba(i, px, py);
                        if (ux >= px && ux <= px + 132 && uy >= py && uy <= py + 130) empezar = selPrueba = i;
                    }
                    if (empezar == PR_NADA && y > 620) menu.pruebas = false;
                } else if (pruebaAbierta == PR_PIXELES) cambiarColor(1);
                else if (pruebaAbierta == PR_VIBRACION || pruebaAbierta == PR_ALTAVOCES || pruebaAbierta == PR_GIRO) {
                    if (y > 620) cerrarPrueba();
                    else if (pruebaAbierta == PR_ALTAVOCES && uy > 70 && uy < 240) sonar(ux > 340 ? S_DER : S_IZQ);
                    else if (pruebaAbierta == PR_VIBRACION && uy > 250 && uy < 290 && ux > 146 && ux < 446) pVib.fuerza = SDL_clamp(int((ux - 146) / 100), 0, 2);
                }
            } else if (menu.ajustes) {
                float ux = (x - 130) / 1.5f, uy = (y - 30) / 1.5f;
                int fila = uy >= 74 && uy <= 154 ? 0 : uy >= 166 && uy <= 246 ? 1 : -1;
                if (fila >= 0 && ux >= 410 && ux <= 606) {
                    filaAjustes = fila;
                    (fila ? fahrenheit : ingles) = ux > 508;
                    guardarAjustes();
                    rehacerFondo = true;
                } else if (y > 620) menu.ajustes = false;
            } else if (menu.informe) {
                if (y > 620 && x > 640) menu.informe = false;
                else if (y > 620) guardarInforme(sv, d);
            } else if (menu.historial) {
                float ux = (x - 130) / 1.5f, uy = (y - 30) / 1.5f;
                if (uy > 20 && uy < 66 && ux > 388 && ux < 622) periodo = SDL_clamp(int((ux - 389) / 78), 0, 2);
                else menu.historial = false;  // un toque fuera de los periodos vuelve al menu
            } else if (menu.abierto) {
                if (x > 340) menu.abierto = false;
                else if (filaMenu(y) >= 0) {  // se elige al soltar, por si se quiere arrastrar
                    menu.op = filaMenu(y);
                    arrastre.activo = true; arrastre.moviendo = false; arrastre.dedo = e.tfinger.fingerId; arrastre.y0 = arrastre.y = y;
                }
            } else {
                int t = tocado(x, y);
                if (t == 4) {
                    menu.abierto = true; menu.op = 0; menu.acerca = menu.fallos = false;
                    ultimoToque = -1;
                } else if (t >= 0) {
                    u32 ahora = SDL_GetTicks();
                    if (t == ultimoToque && ahora - momentoToque < 400) { info = t; ultimoToque = -1; }
                    else { ultimoToque = t; momentoToque = ahora; }
                    sel = t;
                } else {  // fuera de piezas y paneles: se elige la zona de la pantalla
                    sel = (x > 640 ? 1 : 0) + (y > 360 ? 2 : 0);
                    ultimoToque = -1;
                }
            }
        }
        if (!menu.abierto) arrastre = Arrastre();
        if (ordenCambiado && !arrastre.activo && !(padGetButtons(&pad) & HidNpadButton_X)) guardarAjustes();
        if (elegido == OP_INICIO) menu.abierto = false;
        if (elegido == OP_PRUEBAS && menu.abierto) menu.pruebas = true;
        if (empezar == PR_STICKS) { menu.drift = true; prueba = Prueba(); }
        else if (empezar == PR_MICROSD) { menu.test = true; test = Test(); }
        else if (empezar != PR_NADA) abrirPrueba(empezar);
        if (elegido == OP_USB && menu.abierto) { menu.usb = true; usb.escritura = false; usb.rc = 0; }  // cada vez se entra en solo lectura
        if (elegido == OP_AJUSTES && menu.abierto) { menu.ajustes = true; filaAjustes = 0; }
        if (elegido == OP_INFORME && menu.abierto) { menu.informe = true; informe = Informe(); }
        if (elegido == OP_HISTORIAL && menu.abierto) { menu.historial = true; registrarHoy(d); }
        if (elegido == OP_FALLOS && menu.abierto) menu.fallos = true;
        if (elegido == OP_MANDOS && menu.abierto) menu.mandos = true;
        if (elegido == OP_PREGUNTAS && menu.abierto) { menu.preguntas = true; preguntaSel = 0; }
        if (elegido == OP_ACERCA && menu.abierto) menu.acerca = true;
        if (elegido == OP_SALIR) salir = true;
        if (salir) break;

        u32 ahora = SDL_GetTicks();
        if (ahora - ultima >= 1000) {
            Datos antes = d;
            leerSensores(sv, d);
            anotarTemp(d);
            if (ahora - ultimaDiscos >= 10000) { leerDiscos(sv, d); ultimaDiscos = ahora; }
            ultima = ahora;
            if (!igual(antes, d)) rehacerFondo = true;
        }
        if (info == 0 && (infoAntes != 0 || ultima == ahora)) leerVentilador(sv, d);
        if ((info == 1 || info == 3) && infoAntes != info) leerMemorias(info);
        infoAntes = info;
        if (sel != selDibujada) { selDibujada = sel; rehacerFondo = true; }
        if (menu.drift) actualizarPrueba(pad);
        if (menu.test) avanzarTest();
        if (pruebaAbierta == PR_BOTONES && empezar == PR_NADA && actualizarBotones(pad)) cerrarPrueba();
        if (pruebaAbierta == PR_TACTIL && empezar == PR_NADA) actualizarTactil();
        if (pruebaAbierta == PR_VIBRACION) actualizarVibracion(pad);
        if (pruebaAbierta == PR_GIRO) actualizarGiro(pad);
        mostrar(d, sel, menu, info);
    }

    cancelarTest();
    cerrarPrueba();
    desconectarUsb();
    if (ordenCambiado) guardarAjustes();
    arrastre = Arrastre();
    if (grande) TTF_CloseFont(grande);
    if (peq) TTF_CloseFont(peq);
    if (titulo) TTF_CloseFont(titulo);
    vaciarTextos();
    if (lienzo) SDL_DestroyTexture(lienzo);
    if (fondo) SDL_DestroyTexture(fondo);
    if (ren) SDL_DestroyRenderer(ren);
    if (win) SDL_DestroyWindow(win);
    if (ttf) TTF_Quit();
    SDL_Quit();
    if (!listo) avisoArranque(pantalla);
    if (plOk) plExit();
    if (R_SUCCEEDED(sv.ts)) tsExit();
    if (R_SUCCEEDED(sv.psm)) psmExit();
    if (R_SUCCEEDED(sv.ns)) nsExit();
    if (R_SUCCEEDED(sv.i2c)) i2cExit();
    if (R_SUCCEEDED(sv.fan)) fanExit();
    return 0;
}
