// Every label and control reads from the same ordered-pair record.
const el=id=>document.getElementById(id);
const data=JSON.parse(el("dataset").textContent);
const ui={language:"en", size:"250m", origin:1306, destination:25728,
          mode:"network", picked:-1, stress:false};
const lang=(en,es)=>ui.language==="es"?es:en;
const num=n=>n.toLocaleString(ui.language==="es"?"es-PR":"en-US");
const km=cm=>cm>0 && cm<100000 ? (cm/100).toFixed(2)+" m" : (Math.round(cm/1000)/100).toFixed(2)+" km";
const text=(id,t)=>{ el(id).textContent=t; };
const attr=(id,t)=>{ el(id).setAttribute("aria-label",t); el(id).title=t; };
const sites=Object.keys(data.names).map(Number);
sites.sort((a,b)=>data.names[a].localeCompare(data.names[b],"es") || a-b);
const rules=Object.keys(data.plans).filter(n=>n!=="none");
const paths=new Map(data.base.map(([a,b],i)=>[a+"/"+b,i]));
const map=new IslandMap(el("map"),data,inspect);
const keys=[...document.querySelectorAll("[data-es]")].map(node=>[node,node.textContent]);
const plan=()=>data.plans[ui.size];
const tripIndex=()=>paths.get(ui.origin+"/"+ui.destination);
const isTrip=()=>ui.mode==="trip";

function tag(parent,tagName,content) {
  const node=document.createElement(tagName);
  if (content!==undefined) node.textContent=content;
  parent.appendChild(node);
  return node;
}

function localize() {
  document.documentElement.lang=ui.language;
  for (const [node,en] of keys) node.textContent=lang(en,node.dataset.es);
  document.title=document.querySelector("h1").textContent;
  text("language",lang("Español","English"));
  el("language").lang=lang("es","en");
  attr("swap", lang("Reverse the trip","Invertir el viaje"));
  attr("zoomIn", lang("Zoom in","Acercar"));
  attr("zoomOut", lang("Zoom out","Alejar"));
  attr("reset", lang("Fit map to view","Ajustar el mapa"));
  attr("previous",lang("Previous check","Consulta anterior"));
  attr("next",lang("Next check","Consulta siguiente"));
  attr("closeCheck",lang("All checks","Todas las consultas"));
  attr("closeGuide",lang("Close methods","Cerrar el método"));
  el("typeface").hidden=!el("typeface").querySelector("pre").textContent.trim();
  methods();
}

function fillTrips() {
  for (const key of ["origin","destination"]) {
    const box=el(key);
    if (box.length===0) {
      for (const id of sites) {
        box.add(new Option(data.names[id]+" · "+id,id));
      }
    }
    const other=ui[key==="origin"?"destination":"origin"];
    for (const option of box.options) option.disabled=Number(option.value)===other;
    box.value=String(ui[key]);
  }
}

function inspect(i) {
  ui.picked=i;
  render(true);
}

function networkHeader(current) {
  text("summary",lang(num(current.reports.length)+" checks cover 3,660 trips",
                      num(current.reports.length)+" consultas cubren 3,660 viajes"));
  text("premise",lang(
    "With at most one segment closed, every trip that remains possible can stay within twice its shortest open distance.",
    "Si se cierra como máximo un tramo, cada viaje que siga siendo posible puede hacerse en una distancia de hasta el doble de la ruta abierta más corta."));
  const box=el("report");
  box.replaceChildren(new Option(lang("Choose on map or here","Elige aquí o en el mapa"),"-1"));
  current.reports.forEach((r,i)=>{
    const label="#"+(i+1)+" · "+(r[3]/100).toFixed(2)+" m · "+num(current.uses[i])+
      lang(current.uses[i]===1?" trip":" trips",current.uses[i]===1?" viaje":" viajes");
    box.add(new Option(label,i));
  });
  box.value=String(ui.picked);
  text("mapCaption",lang(
    "Select a circle to inspect a check. Nearby circles can overlap. All 61 sites are historical road nodes, with no live status.",
    "Selecciona un círculo para examinar una consulta. Puede haber círculos superpuestos. Los 61 puntos son nodos históricos sin datos en vivo."));
  reportDetail(current);
}

function reportDetail(current) {
  const i=ui.picked;
  if (i<0) return;
  const r=current.reports[i], count=current.uses?.[i], n=r[2];
  const line=segmentLine(data,r);
  detailMap(el("detail"),line);
  text("number",lang("Check ","Consulta ")+(i+1)+lang(" of "," de ")+current.reports.length);
  const distance=(r[3]/100).toFixed(2)+" m";
  const info=lang(
    (n===1?"1 segment":n+" segments")+" over "+distance+". "+
    (count ? (count===1?"One planned route needs":num(count)+" planned routes need")+" this report. " : "")+
    (current.cap>0 && r[3]>current.cap?"A single segment may exceed the cap. ":"")+
    "Chain "+r[0]+", "+(n===1?"position ":"positions ")+r[1]+(n===1?"":" to "+(r[1]+n-1))+".",
    (n===1?"1 tramo":n+" tramos")+" en "+distance+". "+
    (count ? (count===1?"Una ruta requiere":num(count)+" rutas requieren")+" esta consulta. " : "")+
    (current.cap>0 && r[3]>current.cap?"Un tramo individual puede superar el tope. ":"")+
    "Cadena "+r[0]+", "+(n===1?"posición ":"posiciones ")+r[1]+(n===1?"":" a "+(r[1]+n-1))+".");
  text("inspection",info);
  el("detail").setAttribute("aria-label",info);
}

function tripHeader(base,current,row) {
  const [s,t,d]=base;
  const name=id=>data.names[id]+(data.names[s]===data.names[t]?" "+id:"");
  text("summary",name(s)+lang(" to "," a ")+name(t));
  text("premise",lang(
    "With "+current.reports.length+" shared checks and at most one closure, this trip can stay within twice the shortest open distance whenever a route remains.",
    "Con "+current.reports.length+" consultas comunes y un cierre como máximo, si queda una ruta abierta, el viaje puede completarse sin superar el doble de la distancia mínima disponible."));
  text("mapCaption",lang(
    "A is the origin and B is the destination. Both lines show travel on clear roads. Circles mark the shared checks needed by the blue route.",
    "A es el origen y B el destino. Las líneas muestran recorridos sin cierres. Los círculos marcan las consultas comunes necesarias para la ruta azul."));
  text("tripDirect",km(d));
  text("tripClear",km(row[0]));
  text("tripExtra",km(row[0]-d));
  text("tripNeeded",num(row[2].length));
  text("alone",num(row[4]));
  const free=data.plans.none.trips[tripIndex()][0];
  text("without",free<0?lang("No guarantee","Sin garantía"):km(free));
  text("aboutWithout",free<0 ? lang(
    "A clear path exists. Without advance checks, local observations alone cannot guarantee the distance limit for all feasible single closures.",
    "Existe una ruta sin cierres. Sin consultas previas, las observaciones locales no permiten garantizar el límite para todos los cierres individuales que dejan una ruta abierta.") : lang(
    "Without advance checks, the shortest plan that keeps the same guarantee travels "+km(free)+" on clear roads.",
    "Sin consultas previas, el plan más corto que mantiene la misma garantía recorre "+km(free)+" cuando no hay cierres."));
  text("howMany",lang(
    "Planning only this trip with the fewest checks gives "+km(row[5])+" on clear roads. A shared list can use more answers on one trip and fewer across the network.",
    "Si solo se planifica este viaje con el mínimo de consultas, se recorren "+km(row[5])+" sin cierres. Una lista común puede usar más respuestas para un viaje y menos en toda la red."));
  const n=data.disconnect[tripIndex()];
  text("fragility",n===0 ? lang(
    "A route remains after any single closure in the model.",
    "En el modelo queda una ruta abierta ante cualquier cierre individual.") :
    (n===1 ? lang(
      "One segment disconnects this trip if closed. The guarantee excludes this case.",
      "El cierre de un tramo específico impide este viaje. La garantía excluye ese caso.") :
    lang(
      "Closing any one of "+n+" particular segments disconnects this trip. The guarantee excludes those cases.",
      "El cierre de cualquiera de "+n+" tramos específicos impide este viaje. La garantía excluye esos casos.")));
  el("usedChecks").hidden=!row[2].length;
  const list=el("checkList");
  list.replaceChildren();
  for (const i of row[2]) tag(list,"li","#"+(i+1)+" · "+(current.reports[i][3]/100).toFixed(2)+" m");
  testFailure(row[3]);
}

function testFailure(worst) {
  text("stress",ui.stress ? lang("Hide closure test","Ocultar prueba de cierre"):
                        lang("Test one closure","Probar un cierre"));
  el("stress").setAttribute("aria-expanded",String(ui.stress));
  const box=el("case");
  box.hidden=!ui.stress;
  box.replaceChildren();
  if (!ui.stress) return;
  if (!worst.length) {
    tag(box,"p",lang(
      "Every closure on this route either affects a checked segment or disconnects this pair. There is no feasible unreported case to test on the route.",
      "Cada cierre en esta ruta afecta a un tramo consultado o desconecta el origen del destino. No hay ningún cierre sin consultar en la ruta que permita completar el viaje."));
    return;
  }
  const [e,j,walk,back,after,opt]=worst;
  const total=walk+back+after;
  const ratio=(total/opt).toFixed(5);
  tag(box,"p",lang(
    "The red diamond marks a closure with the highest distance ratio among unchecked segments on this route that leave the trip possible. It is on chain "+e+", position "+j+".",
    "El rombo rojo marca un cierre con la mayor razón entre la distancia recorrida y la mínima disponible entre los tramos sin consultar de esta ruta que permiten completar el viaje. Corresponde a la cadena "+e+", posición "+j+"."));
  tag(box,"p",lang(
    "The traveller covers "+km(walk)+" before discovering the closure, retraces "+km(back)+" to the chain entrance, then covers "+km(after)+" on a surviving path.",
    "El viajero recorre "+km(walk)+" hasta detectar el cierre, retrocede "+km(back)+" hasta el inicio de la cadena y completa "+km(after)+" por una ruta abierta."));
  tag(box,"strong",km(total)+lang(" travelled, "," recorridos, ")+km(opt)+lang(
    " with full information. Ratio of "+ratio+" to 1."," con información completa. Relación de "+ratio+" a 1."));
  tag(box,"p",lang(
    "The map retains both clear paths for reference. The numbers use exact centimetres before rounding.",
    "El mapa conserva ambas rutas sin cierres como referencia. Los cálculos usan centímetros exactos antes del redondeo."));
}

function whole(current) {
  const names=lang(["Trip by trip","Remove duplicates","Regroup on those paths","One optimized list"],
                   ["Viaje por viaje","Sin duplicados","Reagrupar en esas rutas","Una lista optimizada"]);
  const totals=[...current.counts,current.reports.length];
  const steps=el("steps");
  steps.replaceChildren();
  totals.forEach((total,i)=>{
    const line=tag(steps,"div");
    line.className="step";
    tag(line,"span",names[i]);
    const progress=tag(line,"i");
    progress.setAttribute("aria-hidden","true");
    tag(progress,"u").style.width=(100*total/totals[0])+"%";
    tag(line,"b",num(total));
  });
  const s=current.scope, cap=current.cap;
  const detail=cap===0?lang("Each check covers one physical segment.","Cada consulta cubre un solo tramo físico.") :
    (cap===-1 ? lang(
      "Any interval on one chain is allowed. "+s.whole+" cover a whole chain.",
      "Se permite cualquier intervalo de una cadena. Hay "+s.whole+" que cubren la cadena entera.") :
      lang(
      "Only a single segment can exceed "+cap/100+" m. This list has "+s.exceptions+" such exceptions.",
      "Solo un tramo individual puede superar los "+cap/100+" m. Esta lista tiene "+s.exceptions+" excepciones."));
  text("scope",lang(
    "The first three counts keep the original routes. Choosing routes together reduces the list to "+totals[3]+" checks over "+num(s.positions)+" segments. ",
    "Las tres primeras cifras mantienen las rutas iniciales. Elegir las rutas en conjunto reduce la lista a "+totals[3]+" consultas sobre "+num(s.positions)+" tramos. ")+detail);
  text("mean",km(current.stats.mean));
  text("explain",lang(
    "extra per trip on average with this minimum list. An equally small list could give different distances.",
    "adicionales por viaje en promedio con esta lista mínima. Otra lista del mismo tamaño podría dar distancias distintas."));
  histogram(current);
  const n=data.plans.none.stats.served;
  text("takeaway",lang(
    "Without advance reports, "+num(n)+" trips can meet the limit under every feasible single closure. The guarantee depends on a route remaining. For "+num(data.disconnect.filter(Boolean).length)+" trips, at least one possible closure cuts all routes. All 3,660 have paths on clear roads.",
    "Sin consultas previas, "+num(n)+" viajes pueden cumplir el límite ante cualquier cierre individual que deje una ruta abierta. La garantía requiere que quede una ruta. En "+num(data.disconnect.filter(Boolean).length)+" viajes existe al menos un cierre que corta todas las rutas. Los 3,660 tienen ruta sin cierres."));
}

function histogram(current) {
  const chart=el("hist");
  const bins=Array.from({length:8},()=>[]);
  data.base.forEach(([, ,d],i)=>{
    const extra=current.trips[i][0]-d;
    bins[Math.floor(extra/1000000)].push([extra,i]);
  });
  const max=Math.max(...bins.map(b=>b.length));
  chart.replaceChildren();
  bins.forEach((bin,i)=>{
    const bar=tag(chart,"button"), n=bin.length;
    tag(bar,"b",num(n));
    tag(bar,"i").style.height=(72*n/max)+"px";
    const lo=i*10, hi=(i+1)*10;
    tag(bar,"small",lo+"–"+hi);
    const desc=lang(num(n)+" trips with at least "+lo+" and under "+hi+" extra km. See a middle example.",
      num(n)+" viajes con al menos "+lo+" y menos de "+hi+" km adicionales. Ver un ejemplo intermedio.");
    bar.title=desc;
    bar.setAttribute("aria-label",desc);
    bar.disabled=!n;
    if (n) {
      bin.sort((a,b)=>a[0]-b[0] || a[1]-b[1]);
      bar.onclick=()=>showTrip(bin[Math.floor((n-1)/2)][1],true);
    }
  });
  const stats=current.stats;
  text("range",lang(
    "Select a bar for a trip in that kilometre range. "+num(stats.shortest)+" trips take a shortest route. For 95% the extra distance is at most "+km(stats.p95)+".",
    "Elige una barra para ver un viaje en ese intervalo de kilómetros. Hay "+num(stats.shortest)+" viajes por la ruta más corta. En el 95% de los casos la distancia adicional no supera los "+km(stats.p95)+"."));
}

function methods() {
  const body=el("methods");
  body.replaceChildren();
  const section=(a,b,c,d)=>{
    tag(body,"h3",lang(a,b));
    tag(body,"p",lang(c,d));
  };
  section("What does the guarantee mean?","¿Qué garantiza el modelo?",
    "A service chooses one list before it knows the requested trip. Answers are instant and correct. At most one segment is closed for the whole trip. We test every ordered pair separately on clear roads and under every single closure that leaves it connected. In each case travel must be at most twice the distance a fully informed traveller would cover in that same case.",
    "Un servicio elige una lista antes de conocer el viaje solicitado. Las respuestas son instantáneas y correctas. Como máximo, un tramo permanece cerrado durante todo el viaje. Se evalúa cada par de origen y destino sin cierres y ante cualquier cierre individual que conserve la conexión. La distancia debe ser, como máximo, el doble de la que recorrería una persona con información completa en ese mismo caso.");
  section("What counts as a check?","¿Qué cuenta como consulta?",
    "One answer says whether an entire interval of consecutive road segments is open. An interval stays on a single chain between retained road nodes. It may include one segment of any length. A cap limits the combined length of a group. Uncapped intervals also stay on one chain. A check is a unit of information. No staffing or inspection cost was measured.",
    "Una respuesta indica si están abiertos todos los tramos consecutivos de un intervalo. Cada intervalo pertenece a una cadena entre dos nodos retenidos de la red. Se admite un solo tramo de cualquier longitud. El tope limita la longitud total de un grupo. Sin tope, el intervalo sigue en una sola cadena. La unidad es una consulta. No se midieron los costos de inspección ni de personal.");
  section("Why are some checks needed?","¿Por qué hacen falta algunas consultas?",
    "The traveller learns the status of adjacent segments at each visited node for free. When a closure leaves the trip possible, a route needs a check if discovering the blockage at the attempted step would leave too little distance to recover, or no way out. The circles in the trip view show exactly those answers for the displayed route. Another route might need fewer.",
    "En cada nodo visitado se conoce gratis el estado de los tramos adyacentes. Si el cierre deja una ruta desde el origen, hace falta consultar un tramo si descubrir el cierre al llegar a él dejaría muy poco margen para completar el viaje o impediría llegar. Los círculos en la vista del viaje señalan esas consultas para la ruta mostrada. Otra ruta podría necesitar menos.");
  section("How to read the comparison","Cómo interpretar la comparación",
    "First minimize each trip’s checks, breaking ties by clear distance. Next remove identical questions, then regroup required positions on those same paths. Finally optimize one list over all routes. The study supplies separate proofs that no shorter list works. The trip view shows a shortest guaranteed clear path for that particular shared list. A different list of the same size may perform differently.",
    "Primero se minimizan las consultas de cada viaje y se desempata por la distancia sin cierres. Luego se quitan las preguntas idénticas y se reagrupan las posiciones necesarias en esas mismas rutas. Finalmente se optimiza una lista para todas las rutas. El estudio demuestra por separado que ninguna lista más corta funciona. Se muestra una ruta mínima sin cierres que mantiene la garantía para esa lista común. Otra lista del mismo tamaño podría dar resultados distintos.");
  section("Testing a closure","Prueba de cierre",
    "A failed check identifies a broken chain. With at most one closure, a shortest route avoiding that chain is optimal. Otherwise the model follows its clear plan until a planned step is blocked. It takes a shortest recovery from there. The example maximizes the ratio over feasible, unchecked closures on that route. The clear case can have a higher ratio. Positions and chain IDs start at zero. Check numbers refer to this list only.",
    "Si la respuesta indica un cierre se identifica la cadena afectada. Ante un solo cierre, la ruta más corta que evita esa cadena es óptima. En otro caso se sigue el plan sin cierres hasta encontrar un tramo bloqueado y se toma desde allí la ruta disponible más corta. El ejemplo maximiza la proporción entre los cierres de la ruta en tramos sin consultar que permiten completar el viaje. La proporción sin cierres puede ser mayor. Las posiciones y los identificadores de cadena empiezan en cero. El número de consulta corresponde solo a esta lista.");
  if (data.study) planningMethods(section);
  section("Historical scope and limits","Alcance histórico y límites",
    "The sample has 62 inventory entries snapped to 61 road nodes on the main island. The 3,660 directed trips have equal weight. The January 2018 map uses simplified direction flags and omits turn restrictions, traffic and time. The shared-list model uses no storm closure observations. Multiple closures, stale information or direction errors can invalidate its guarantees. These data establish neither current access nor medical outcomes.",
    "Las 62 entradas del inventario se asignan a 61 nodos viales de la isla grande. Los 3,660 viajes dirigidos tienen el mismo peso. El mapa de enero de 2018 simplifica los sentidos de circulación y omite restricciones de giro, tráfico y tiempos. El modelo de lista común no usa cierres observados durante un huracán. Varios cierres, información desactualizada o errores de sentido pueden invalidar las garantías. Los datos no acreditan acceso actual ni resultados médicos.");
  section("Using the map and tables","Cómo usar el mapa y las tablas",
    "Zoom with the buttons or the plus and minus keys. Drag or use arrow keys after zooming. Home restores the initial view. The map generalizes the coastline and shows selected streets. The trip CSV from Whole network or One trip gives one ordered pair per row for the selected list. Distances in columns ending in cm use centimetres. A value of −1 means no guaranteed path without checks.",
    "Usa los botones o las teclas de suma y resta para cambiar la escala. Tras ampliar, arrastra el mapa o usa las flechas. La tecla Inicio restablece la vista. El mapa simplifica la costa y muestra una selección de carreteras. En el CSV de viajes de Toda la red o Un viaje, cada fila representa un viaje para la lista elegida. Las distancias en columnas terminadas en cm están en centímetros. El valor −1 indica que no se puede garantizar el viaje sin consultas.");
}

function legend(route,closed) {
  const key=el("legend");
  key.replaceChildren();
  function item(style,en,es) {
    const span=tag(key,"span");
    tag(span,"i").className=style;
    span.append(lang(en,es));
  }
  if (route) {
    item("route","With guarantee","Con garantía");
    item("direct","Shortest","Más corta");
  } else item("site","Study site","Punto de estudio");
  item("check",route?"Needed check":"Shared check",route?"Consulta necesaria":"Consulta común");
  if (closed) item("closure","Closure","Cierre");
}

function render(refit=false) {
  const i=tripIndex(), current=plan(), base=data.base[i], trip=isTrip();
  const record=trip ? current.trips[i] : null;
  const closed=!!(record && ui.stress && record[3].length);
  const comparing=ui.mode==="compare";
  el("network").setAttribute("aria-pressed",String(ui.mode==="network"));
  el("compare").setAttribute("aria-pressed",String(comparing));
  el("trip").setAttribute("aria-pressed",String(trip));
  for (const size of rules) {
    const node=el("size-"+size);
    node.setAttribute("aria-checked",String(size===ui.size));
    node.tabIndex=size===ui.size ? 0 : -1;
  }
  for (const id of ["pick","overall","takeaway"]) el(id).hidden=trip || comparing;
  for (const id of ["journey","pair"]) el(id).hidden=!trip;
  el("inspect").hidden=trip || ui.picked<0;
  el("example").hidden=comparing;
  if (compare) compare.display(comparing);
  if (comparing) return compare.render(refit);
  if (trip) {
    fillTrips();
    tripHeader(base,current,record);
  } else {
    networkHeader(current);
    whole(current);
  }
  legend(trip,closed);
  el("map").setAttribute("aria-label",el("summary").textContent+" · "+el("legend").innerText.replaceAll("\n",", "));
  map.setScene({plan:current,base,record,picked:ui.picked,language:ui.language,stress:closed},refit);
}

function showTrip(i,focus) {
  const [origin,destination]=data.base[i];
  Object.assign(ui,{mode:"trip",picked:-1,origin,destination,stress:false});
  render(true);
  if (focus) {
    el("origin").focus({preventScroll:true});
    document.querySelector(".intro").scrollIntoView({block:"start"});
  }
}

function setSize(size) {
  ui.size=size;
  ui.picked=-1;
  ui.stress=false;
  render(true);
}

function saveCSV() {
  const out=["origin,destination,shortest_cm,shared_clear_cm,shared_needed,no_checks_clear_cm,individual_minimum,individual_clear_cm,span,disconnecting_segments"];
  const current=plan();
  data.base.forEach(([s,t,d],i)=>{
    const r=current.trips[i];
    out.push([s,t,d,r[0],r[2].length,data.plans.none.trips[i][0],r[4],r[5],ui.size,data.disconnect[i]].join(","));
  });
  download("puerto-rico-"+ui.size+".csv",out);
}

function download(file,out) {
  const url=URL.createObjectURL(new Blob([out.join("\n")+"\n"],{type:"text/csv;charset=utf-8"}));
  const link=document.createElement("a");
  link.href=url; link.download=file;
  link.click();
  setTimeout(()=>URL.revokeObjectURL(url),30000);
}

function actions() {
  el("network").onclick=()=>{
    Object.assign(ui,{mode:"network",picked:-1,stress:false});
    render(true);
  };
  el("trip").onclick=()=>showTrip(tripIndex(),false);
  el("language").onclick=()=>{
    ui.language=lang("es","en");
    localize();
    render();
  };
  el("method").onclick=el("sources").onclick=()=>{
    const modal=el("guide");
    modal.showModal();
    modal.scrollTop=0;
  };
  el("closeGuide").onclick=()=>el("guide").close();
  el("guide").onclick=e=>{
    if (e.target!==el("guide")) return;
    const b=e.target.getBoundingClientRect();
    if (e.clientX<b.left || e.clientX>b.right || e.clientY<b.top || e.clientY>b.bottom) e.target.close();
  };
  for (const name of rules) el("size-"+name).onclick=()=>setSize(name);
  el("sizes").onkeydown=e=>{
    const k={ArrowLeft:-1,ArrowRight:1,ArrowUp:-1,ArrowDown:1}[e.key];
    if (!k) return;
    e.preventDefault();
    setSize(rules[(rules.indexOf(ui.size)+rules.length+k)%rules.length]);
    el("size-"+ui.size).focus();
  };
  el("report").onchange=e=>inspect(Number(e.target.value));
  el("closeCheck").onclick=()=>{ inspect(-1); el(ui.mode==="compare"?"shareCheck":"report").focus(); };
  const reportCount=()=>map.scene.plan.reports.length;
  el("previous").onclick=()=>inspect((ui.picked+reportCount()-1)%reportCount());
  el("next").onclick=()=>inspect((ui.picked+1)%reportCount());
  el("example").onclick=()=>showTrip(plan().trips.findIndex(r=>r[2].includes(ui.picked)),true);
  for (const name of ["origin","destination"]) {
    el(name).onchange=e=>{
      ui[name]=Number(e.target.value);
      showTrip(tripIndex(),false);
    };
  }
  el("swap").onclick=()=>showTrip(paths.get(ui.destination+"/"+ui.origin),false);
  el("stress").onclick=()=>{
    ui.stress=!ui.stress;
    render(true);
    if (ui.stress) el("case").scrollIntoView({block:"nearest"});
  };
  el("saveCSV").onclick=saveCSV;
}

const compare=data.study ? comparisonControls() : null;
localize();
actions();
el("atlas").hidden=false;
render(true);
document.fonts.ready.then(()=>map.draw());
window.addEventListener("beforeprint",()=>map.draw());
