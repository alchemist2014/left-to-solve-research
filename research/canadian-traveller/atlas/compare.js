// Compare three questions at the same span. The original map keeps its own state.
function planningMethods(section) {
  section("Choosing a shared list","Elección de la lista común",
    "Each comparison uses groups up to 250 m or single segments of any length. A trip-specific check applies to one trip, selected after its origin and destination are known but before departure. The shared list serves any trip. The lists for different allowances can be chosen separately. With a fixed order, each allowance takes the first few entries from one list. The two orders minimize the largest excess in counts or in percentage over all allowances. No percentage applies when both counts are zero.",
    "Se admiten grupos de hasta 250 m o un solo tramo de cualquier longitud. Una consulta propia se asigna a un viaje tras conocer el origen y el destino, antes de salir. La lista común sirve para cualquier viaje. Se puede elegir una lista distinta por límite. Con un orden fijo se toman las primeras consultas de una misma lista. Los dos órdenes minimizan el mayor exceso en cantidad o en porcentaje entre todos los límites. Cuando ambos valores son cero no se calcula un porcentaje.");
  section("Adding checks","Cómo ampliar la lista",
    "We keep the original 188 checks. One method repeatedly selects the best next shared check for total clear distance. The other selects the best two together when at least two places remain and finishes with one. We compare them at equal counts. Savings are relative to the original list. Only checks are mapped here.",
    "Se conservan las 188 consultas originales. Un método añade de una en una las consultas que más reducen la distancia total sin cierres. El otro busca la mejor pareja mientras hay cupo para dos y termina con una consulta. Se comparan con el mismo número de consultas. El ahorro se mide frente a la lista original. Aquí solo se muestran las consultas en el mapa.");
  section("Sharing a fixed allowance","Reparto de las consultas propias",
    "With the original 188 shared checks, allow up to 20 more for any one trip. A budget limits the sum of these allowances over the 3,660 possible requests. A single trip can use only its own allocation. The average weights each request equally. Beyond 61,919 additional checks, no trip can save more within the cap of 20. Ratios in this comparison use clear distances. All choices still protect against one closure, subject to a route remaining.",
    "Además de las 188 consultas comunes originales, cada viaje admite hasta 20 consultas propias. Se limita la suma de las asignaciones entre las 3,660 solicitudes posibles. Cada viaje puede usar solo las suyas. Todas las solicitudes pesan lo mismo en el promedio. Más de 61,919 consultas adicionales no aportan ahorro bajo el límite de 20. Las proporciones de esta comparación se calculan sin cierres. Se mantiene la garantía ante un cierre si el viaje sigue siendo posible.");
  section("Priority choices","Criterios de prioridad",
    "First compare the shortest total distance against minimizing the maximum ratio and breaking ties by total distance. The third choice at 18,300 preserves the best maximum ratio, then minimizes the largest increase relative to one recorded shortest-total allocation, then minimizes total distance. The exported tables use stable site IDs and centimetres. The priority table lists a fraction for the best maximum ratio.",
    "Se compara la menor distancia total con minimizar primero la mayor proporción y desempatar por distancia total. Con 18,300 consultas, la tercera opción conserva la mejor proporción máxima, minimiza el mayor aumento frente a una asignación concreta de menor distancia total y luego minimiza la distancia total. Se exportan identificadores fijos de los lugares y distancias en centímetros. La tabla de prioridades expresa la mejor proporción máxima como fracción.");
}

function comparisonControls() {
  const {order,intervals,upgrade,allocation}=data.study;
  const ref=data.plans["250m"];
  const before=ref.trips.map(r=>r[0]), n=before.length;
  const sum=arr=>arr.reduce((a,b)=>a+b,0);
  const total=sum(before), direct=sum(data.base.map(b=>b[2]));
  const fixed=(v,digits=2)=>v.toLocaleString(lang("en-US","es-PR"),{
    minimumFractionDigits:digits, maximumFractionDigits:digits
  });
  const kmSum=x=>fixed(x/100000)+" km";
  const meters=x=>fixed(x/100)+" m";
  const delta=x=>x===0?lang("None","Ninguno"):(x>0?"+":"−")+meters(Math.abs(x));
  const byName=name=>allocation.detail[name];
  const names=["total","worst","limited"];
  const choices=()=>lang(["Total first","Worst ratio first","Limit increases"],
                         ["Menor total","Peor proporción","Limitar aumentos"]);
  const original=order.independent[0];
  const ticks=upgrade.pairs.map(r=>r.k);
  const separate=order.independent.map(x=>x.length);
  const entries=separate.map((count,i)=>[i,count,order.additive.counts[i],order.ratio.counts[i]]);
  const range=allocation.priority;
  const budgets=[];
  let price=0, premium=0, mark=0;
  for (const [k,cm] of range.minimum.entries()) {
    price+=cm;
    premium+=range.premium[k];
    if (mark+1<range.roof.length && range.roof[mark+1][0]===k) mark++;
    const [,num,den]=range.roof[mark];
    budgets.push([k,price,num,den,price+premium,premium]);
  }
  const details=names.map(name=>{
    const rows=byName(name);
    let cost=0, roof=0, longer=0;
    rows.forEach(([,w],i)=>{
      cost+=w;
      roof=Math.max(roof,w/data.base[i][2]);
      if (w>byName("total")[i][1]) longer++;
    });
    return {cost,roof,longer};
  });

  const view={section:"share",b:10,order:"independent",round:13,buy:"pairs",budget:18300,
              trip:paths.get("20949/60114")};
  const changes={};
  for (const name of ["singles","pairs"]) {
    const current=Array(n).fill(0);
    changes[name]=new Map();
    for (const row of upgrade[name]) {
      for (const [i,gain] of row.changes) current[i]+=gain;
      changes[name].set(row.k,current.slice());
    }
  }
  const planTotals=()=>view.order==="independent" ? separate : order[view.order].counts;
  const currentBudget=()=>ticks[view.round];
  const atAnchor=()=>view.budget===18300;
  const subviews=["share","extras","priorities"];
  const active=()=>ui.mode==="compare";
  const showing=key=>active() && view.section===key;
  const setPressed=(key,on)=>el(key).setAttribute("aria-pressed",String(on));

  function display(on) {
    el("lab").hidden=el("context").hidden=el("viewOptions").hidden=!on;
    document.querySelector(".intro").hidden=el("sizes").hidden=el("saveCSV").hidden=on;
    const first=showing("share"), add=showing("extras"), divide=showing("priorities");
    const detailed=divide && atAnchor();
    el("island").hidden=divide;
    for (const name of subviews) setPressed(name,view.section===name);
    el("sharing").hidden=el("ordering").hidden=el("exportPlans").hidden=!first;
    el("upgrading").hidden=el("complements").hidden=el("exportExtras").hidden=!add;
    el("allocating").hidden=el("trade").hidden=el("exportSeries").hidden=!divide;
    el("detailStory").hidden=el("exportDetail").hidden=!detailed;
    el("planJourney").hidden=!(detailed || add);
    el("locationBar").hidden=divide;
    el("whichOrder").hidden=!first;
    el("whichBuy").hidden=!add;
    el("anchorBudget").disabled=atAnchor();
  }

  function row(body,values,selected=false) {
    const tr=tag(body,"tr");
    if (selected) tr.className="current";
    tag(tr,"th",values[0]).scope="row";
    for (const v of values.slice(1)) tag(tr,"td",v);
  }

  function bars(id,series,index,values,desc,choose) {
    const box=el(id);
    box.replaceChildren();
    const top=Math.max(1,...series.flat());
    values.forEach((v,i)=>{
      const group=tag(box,"button");
      const name=desc(v,i);
      group.title=name;
      group.setAttribute("aria-label",name);
      group.setAttribute("aria-pressed",String(index===i));
      group.tabIndex=-1;  // the adjacent labelled slider reaches each value
      for (const line of series) {
        const bar=tag(group,"i");
        bar.style.height=(line[i]?Math.max(1,100*line[i]/top):0)+"%";
      }
      group.className="bar";
      const tick=tag(group,"small",String(v));
      if (values.length>16 && i%5!==0) tick.className="minor";
      group.onclick=()=>choose(i);
    });
  }

  function share() {
    const b=view.b, required=separate[b], policy=view.order;
    el("order").value=policy;
    el("allowance").value=String(b);
    text("perTrip",b);
    text("question",lang("How short can the shared list be?","¿Cuánto se puede acortar la lista común?"));
    text("setup",lang(
      "Choose checks that serve any of 3,660 trips. Once a trip is known, allow a few more checks just for that trip.",
      "Elige consultas comunes para los 3,660 viajes. Cuando se conozca el viaje, se podrán añadir consultas solo para ese viaje."));
    text("sharedCount",required);
    text("orderExcess",order.additive.counts[b]);
    text("orderPercent",order.ratio.counts[b]);
    const enExtra=b===1?"1 extra check":b+" extra checks";
    const esExtra=b===1?"1 consulta propia":b+" consultas propias";
    text("shareSummary",b===0?lang(
      "With no trip-specific checks, the smallest list has 188 entries.",
      "Sin consultas propias, la lista más corta tiene 188 entradas."):
      lang("Allowing up to "+enExtra+" per trip cuts the minimum from 188 to "+required+".",
           "Con un límite de "+esExtra+" por viaje, el mínimo baja de 188 a "+required+"."));
    text("shareMarginal",b===25?lang(
      "The shared list can be empty. Some trips still need their own checks.",
      "La lista común puede quedar vacía. Algunos viajes aún necesitan consultas propias."):
      lang("At "+(b+1)+" per trip, the separate minimum is "+separate[b+1]+".",
           "Con "+(b+1)+" por viaje, el mínimo por separado es "+separate[b+1]+"."));
    const sizes=planTotals();
    const menu=el("order").selectedOptions[0].textContent;
    text("comparisonKey",menu+lang(" by allowance per trip"," según el límite por viaje"));
    bars("sharingChart",[sizes],b,separate.map((_,k)=>k),
      i=>lang(i+" per trip, "+sizes[i]+" shared. ",i+" por viaje, "+sizes[i]+" comunes. ")+menu,
      i=>{ view.b=i; changed(); });
    el("allRows").replaceChildren();
    entries.forEach((r,i)=>row(el("allRows"),r,i===b));
    const ids=policy==="independent"?order.independent[b]:order[policy].full.slice(0,sizes[b]);
    return {cap:25000,reports:ids.map(i=>intervals[i]),model:menu};
  }

  function extras() {
    text("question",lang("Which trips get shorter?","¿Qué viajes se acortan?"));
    text("setup",lang(
      "Keep all 188 original checks. Compare adding one at a time with choosing pairs to cut total travel across all 3,660 trips.",
      "Conserva las 188 consultas originales. Compara elegir de una en una con elegir por parejas para acortar la distancia total de los 3,660 viajes."));
    const k=currentBudget(), a=upgrade.singles[k], b=upgrade.pairs[view.round];
    el("buy").value=view.buy;
    el("round").value=String(view.round);
    text("extraCount",k);
    el("round").setAttribute("aria-valuetext",lang(k+" extra checks",k+" consultas adicionales"));
    text("singleSave",kmSum(total-a.totalCm));
    text("pairSave",kmSum(total-b.totalCm));
    text("singleHits",num(a.improved));
    text("pairHits",num(b.improved));
    const diff=a.totalCm-b.totalCm;
    const percent=diff===0?"":fixed(100*Math.abs(diff)/(total-a.totalCm))+"%";
    const statement=diff===0 ? lang("Both methods save the same distance.","Ambos métodos ahorran la misma distancia.") :
      (diff>0 ? lang("Choosing pairs saves "+percent+" more distance than choosing one at a time.",
                     "Elegir por parejas ahorra un "+percent+" más de distancia que elegir de una en una."):
                lang("Choosing pairs saves "+percent+" less distance than choosing one at a time.",
                     "Elegir por parejas ahorra un "+percent+" menos de distancia que elegir de una en una."));
    text("extraBenefit",k===0?lang(
      "Both methods start with the same 188 checks.",
      "Ambos métodos empiezan con las mismas 188 consultas."):statement);
    const delta=changes.pairs.get(k).map((gain,i)=>gain-changes.singles.get(k)[i]);
    const shorter=delta.filter(x=>x>0).length, longer=delta.filter(x=>x<0).length;
    text("headToHead",lang(
      "Compared with singles, pairs make "+num(shorter)+" trips shorter and "+num(longer)+" longer. "+num(n-longer-shorter)+" stay the same.",
      "Frente a la selección individual, las parejas acortan "+num(shorter)+" viajes y alargan "+num(longer)+". Otros "+num(n-shorter-longer)+" quedan iguales."));
    const lines=[ticks.map(j=>total-upgrade.singles[j].totalCm),upgrade.pairs.map(r=>total-r.totalCm)];
    bars("upgradeChart",lines,view.round,ticks,(m,i)=>
      lang(m+" more checks. Saved "+kmSum(lines[0][i])+" with singles and "+kmSum(lines[1][i])+" with pairs.",
           m+" consultas adicionales. Ahorro de "+kmSum(lines[0][i])+" de una en una y "+kmSum(lines[1][i])+" por parejas."),
      i=>{ view.round=i; changed(); });
    const ex=upgrade.example;
    text("bothNeeded",lang(
      "Starting from the original list, checking the first six segments of chain 75359 saves nothing by itself. The same holds for the next four. Together they save "+kmSum(ex.gain)+" across "+ex.hits+" trips. Another pair saves even more in the first round.",
      "En la lista original, consultar los primeros seis tramos de la cadena 75359 no produce ahorro por sí solo. Lo mismo ocurre con los cuatro siguientes. Ambas consultas juntas ahorran "+kmSum(ex.gain)+" en "+ex.hits+" viajes. Otra pareja ahorra aún más en la primera ronda."));
    const stages=upgrade[view.buy].filter(r=>r.k<=k);
    const added=stages.flatMap(r=>r.added);
    const last=stages.at(-1);
    const ids=[...original,...added];
    const role=ids.map((id,i)=>i<original.length?"":last.added.includes(id)?"new":"prior");
    return {cap:25000,reports:ids.map(i=>intervals[i]),role,
            model:el("buy").selectedOptions[0].textContent,last};
  }

  function geography(current,refit) {
    const box=el("shareCheck"), list=current.reports, extras=!!current.role;
    if (ui.picked>=list.length) ui.picked=-1;
    const placeholder=list.length?lang("Choose on map or here","Elige aquí o en el mapa"):
                                  lang("No shared checks","Sin consultas comunes");
    box.replaceChildren(new Option(placeholder,"-1"));
    list.forEach((r,i)=>{
      const status=current.role?.[i];
      const prefix=status==="new"?lang("Latest · ","Última · "):
                   status==="prior"?lang("Added · ","Adicional · "):"";
      box.add(new Option(prefix+"#"+(i+1)+" · "+(r[3]/100).toFixed(2)+" m",i));
    });
    box.disabled=!list.length;
    box.value=String(ui.picked);
    el("inspect").hidden=ui.picked<0;
    const used=new Set();
    for (const [e,i,n] of list) {
      for (let j=i; j<i+n; ++j) used.add(e+"/"+j);
    }
    const repeats=sum(list.map(r=>r[2]))-used.size;
    const coverage=lang(
      (list.length===1?"One shared check covers ":list.length+" shared checks cover ")+
        (used.size===1?"one segment.":num(used.size)+" distinct segments."),
      (list.length===1?"Una consulta común cubre ":list.length+" consultas comunes cubren ")+
        (used.size===1?"un tramo.":num(used.size)+" tramos distintos."));
    const more=extras && current.last.k ? lang(
      " The latest step shortens "+num(current.last.stepHits)+" trips.",
      " El último paso acorta "+num(current.last.stepHits)+" viajes."):
      (repeats?lang(" Some checks overlap."," Algunas consultas se superponen."):"");
    text("spanNote",coverage+more);
    text("mapCaption",list.length ? lang(
      "Select a marker or use the check list. Close markers can overlap. The map shows shared checks only.",
      "Elige una marca o usa la lista de consultas. Las marcas cercanas pueden superponerse. Solo se muestran consultas comunes."):
      lang("No shared checks are needed at this allowance.","Con este límite no se necesitan consultas comunes."));
    reportDetail(current);
    legend(false,false);
    if (extras) {
      for (const [key,label] of [
        ["prior",lang("Earlier addition","Adición previa")],
        ["new",lang("Latest addition","Última adición")]]) {
        if (current.role.includes(key)) {
          const span=tag(el("legend"),"span");
          tag(span,"i").className=key;
          span.append(label);
        }
      }
    }
    el("map").setAttribute("aria-label",current.model+". "+coverage+more);
    map.setScene({plan:current,picked:ui.picked,language:ui.language},refit);
  }

  function budgetUpdate() {
    const b=view.budget, [,small,numr,den,worst,extra]=budgets[b];
    el("budget").value=el("budgetNumber").value=String(b);
    text("question",lang("What if the worst trip comes first?","¿Y si se prioriza el peor viaje?"));
    text("setup",lang(
      "Keep 188 shared checks. Give each trip up to 20 more. Change the total allowance to see how the priorities affect clear travel.",
      "Conserva 188 consultas comunes. Asigna hasta 20 más a cada viaje. Cambia el total para ver cómo influyen las prioridades en la distancia sin cierres."));
    const mean=x=>fixed((x-direct)/(100000*n),3)+" km";
    text("minimumDetour",mean(small));
    text("worstDetour",mean(worst));
    text("increase",extra && extra*2<n?"< 0.01 m":meters(extra/n));
    const exact=numr+"/"+den;
    el("roof").title=exact;
    text("roof",fixed(numr/den,5)+" ×");
    text("ratioInfo",lang(
      "A ratio of 1.4 means 40% farther than a shortest clear route. Each mean detour is measured above those shortest distances.",
      "Una proporción de 1.4 indica un 40% más de distancia que la ruta más corta sin cierres. El desvío medio se mide respecto a esas distancias mínimas."));
    const average=b>0 && b/n<0.005?lang("less than 0.01","menos de 0.01"):fixed(b/n);
    text("perRequest",lang(
      (b===1?"One check":num(b)+" checks")+" across 3,660 possible trips, "+average+" per trip on average. Any one trip can use only its own share.",
      (b===1?"Una consulta":num(b)+" consultas")+" para 3,660 viajes posibles, con un promedio de "+average+" por viaje. Cada viaje solo puede usar su propia asignación."));
    const rise=b && worst-budgets[b-1][4];
    text("budgetNote",rise>0 && b!==3277 ? lang(
      "From "+num(b-1)+" to "+num(b)+", the lowest achievable maximum ratio falls, yet the total under that priority rises by "+kmSum(rise)+". This happens at 123 steps.",
      "Al pasar de "+num(b-1)+" a "+num(b)+" mejora la peor proporción, aunque el total con esa prioridad sube "+kmSum(rise)+". Ocurre en 123 pasos."):
      (b===3277?lang(
         "The extra distance from prioritizing the worst ratio peaks here, at "+kmSum(extra)+" over all trips.",
        "La distancia que se suma al priorizar la peor proporción llega aquí al máximo, "+kmSum(extra)+" entre todos los viajes."):
        lang("At 3,285 checks the maximum ratio reaches its lowest possible value. The cap of 20 per trip prevents further improvement in that ratio.",
             "La mejor proporción máxima se alcanza con 3,285 consultas. El tope de 20 por viaje impide mejorarla más.")));
    if (rise>0) {
      const previous=budgets[b-1].slice(2,4).join("/");
      el("budgetNote").append(lang(" Exact ratios go from "+previous+" to "+exact+".",
        " La proporción exacta pasa de "+previous+" a "+exact+"."));
    }
    attr("budget",lang("Sum of trip allowances","Suma de las asignaciones por viaje"));
    attr("premium",lang(
      "The mean increase peaks at 3,277 checks, then reaches zero permanently at 46,328. At "+num(b)+" it is "+el("increase").textContent+".",
      "El aumento medio llega al máximo con 3,277 consultas y se mantiene en cero a partir de 46,328. Con "+num(b)+" es de "+el("increase").textContent+"."));
    plot();
    if (!atAnchor()) return;
    text("benefits",lang(
      "Minimizing the worst clear ratio first and the total distance second adds 23.65 m per trip on average. Relative to the shortest total, 99 trips get shorter, 166 get longer and 3,395 stay the same. Two trips get 7.17 km longer each.",
      "Minimizar primero la peor proporción sin cierres y después la distancia total añade 23.65 m por viaje en promedio. Frente al menor total, 99 viajes se acortan, 166 se alargan y 3,395 quedan iguales. Dos se alargan 7.17 km cada uno."));
    text("maximumChange",lang(
      "Keeping the same worst ratio, the third plan first limits the largest increase to 518.13 m, then minimizes the total. The burden spreads to 412 trips. Avoiding every increase relative to this reference would require 383 more checks.",
      "Con la misma peor proporción, el tercer plan limita primero el mayor aumento a 518.13 m y luego minimiza el total. El aumento se reparte entre 412 viajes. Evitar todo aumento frente a esta referencia exigiría 383 consultas más."));
    const rows=el("detailRows");
    rows.replaceChildren();
    details.forEach(({cost,roof,longer},i)=>row(rows,[choices()[i],mean(cost),fixed(roof,3)+" ×",
      i?num(longer):lang("Reference","Referencia")]));
  }

  // The axes use budget and centimetres. Include both extremes of each pixel bin.
  function plot() {
    if (!showing("priorities")) return;
    const board=el("premium"), w=board.clientWidth, h=board.clientHeight;
    if (!w || !h) return;
    const d=Math.min(window.devicePixelRatio||1,2);
    board.width=Math.round(w*d); board.height=Math.round(h*d);
    const c=board.getContext("2d");
    c.scale(d,d);
    const px=x=>x*(w-2)/(budgets.length-1)+1;
    const py=y=>h-9-(h-23)*y/(1600*n*100);
    c.font="900 12px Atlas,Lato,sans-serif";
    c.textAlign="right";
    for (const meters of [0,800,1600]) {
      const y=py(meters*n*100);
      c.fillStyle="#cae0e8";
      c.fillRect(0,y,w,1);
      c.fillStyle="#375465";
      c.fillText(num(meters)+" m",w-4,y-4);
    }
    c.beginPath(); c.moveTo(1,py(0));
    let j=0;
    for (let x=0; x<w; x++) {
      let low=Infinity,high=0;
      while (j<budgets.length && px(j)<x+1) {
        const q=budgets[j++][5];
        low=Math.min(low,q); high=Math.max(high,q);
      }
      if (low===Infinity) continue;
      c.lineTo(x,py(low)); c.lineTo(x,py(high));
    }
    c.lineTo(w-1,py(0)); c.strokeStyle="#0052bf"; c.lineWidth=1.5; c.stroke();
    c.fillStyle="#0052bf18"; c.fill();
    const x=px(view.budget), y=py(budgets[view.budget][5]);
    c.strokeStyle="#123249";
    c.beginPath(); c.moveTo(x,9); c.lineTo(x,h); c.stroke();
    c.beginPath(); c.arc(x,y,5.4,0,2*Math.PI); c.fillStyle="#f4ae2e";
    c.fill(); c.stroke();
  }

  function tripRows(i) {
    if (showing("priorities"))
      return names.map((name,j)=>[choices()[j],...byName(name)[i]]);
    const k=currentBudget();
    return [[lang("Original","Original"),0,before[i]],
            [lang("One at a time","De una en una"),k,before[i]-changes.singles.get(k)[i]],
            [lang("Two at a time","De dos en dos"),k,before[i]-changes.pairs.get(k)[i]]];
  }

  function difference(i) {
    const r=tripRows(i);
    return showing("priorities")?r[1][2]-r[0][2]:r[2][2]-r[1][2];
  }

  function choice() {
    if (el("planJourney").hidden) return;
    const i=view.trip, [s,t,d]=data.base[i];
    for (const key of ["planFrom","planTo"]) {
      const box=el(key);
      if (!box.length) for (const id of sites) box.add(new Option(data.names[id]+" · "+id,id));
      const first=key==="planFrom";
      for (const option of box.options) option.disabled=Number(option.value)===(first?t:s);
      box.value=String(first?s:t);
    }
    text("pairLabel",data.names[s]+" · "+s+lang(" to "," a ")+data.names[t]+" · "+t);
    const specific=showing("priorities"), deltaCm=difference(i);
    const name=lang(specific?"Worst ratio first":"Choosing pairs",
                    specific?"Priorizar la peor proporción":"Elegir por parejas");
    const ref=lang(specific?"minimum total":"one at a time",
                   specific?"minimizar el total":"elegir de una en una");
    const action=deltaCm===0?lang("leaves this trip unchanged","mantiene igual este viaje"):
      lang("makes this trip "+meters(Math.abs(deltaCm))+(deltaCm>0?" longer":" shorter"),
           (deltaCm>0?"alarga":"acorta")+" el viaje "+meters(Math.abs(deltaCm)));
    text("pairChange",name+" "+action+lang(" compared with "," frente a ")+ref+".");
    text("checksType",specific?lang("Trip checks","Propias"):lang("Added checks","Adicionales"));
    const rows=tripRows(i);
    const body=el("individualRows");
    body.replaceChildren();
    rows.forEach(([which,q,w],j)=>row(body,[which,num(q),km(w),
      j?delta(w-rows[0][2]):lang("Reference","Referencia")]));
    text("compareDirect",lang("Direct clear distance is "+km(d)+". Changes are relative to the first row.",
         "La distancia mínima sin cierres es de "+km(d)+". Los cambios se miden frente a la primera fila."));
    const diff=data.base.map((_,j)=>difference(j));
    view.long=diff.indexOf(Math.max(...diff));
    view.short=diff.indexOf(Math.min(...diff));
    el("loses").disabled=diff[view.long]<=0;
    el("gains").disabled=diff[view.short]>=0;
  }

  function exports() {
    el("exportPlans").onclick=()=>download("puerto-rico-orders.csv",[
      "allowance,independent,least_excess,least_percentage",
      ...entries.map(row=>row.join(","))]);
    el("exportExtras").onclick=()=>{
      const k=currentBudget();
      download("puerto-rico-additions-"+k+".csv",[
        "origin,destination,shortest_cm,original_cm,added,single_saving_cm,pair_saving_cm",
        ...data.base.map(([s,t,d],i)=>[s,t,d,before[i],k,
          changes.singles.get(k)[i],changes.pairs.get(k)[i]].join(","))]);
    };
    el("exportSeries").onclick=()=>download("puerto-rico-budgets.csv",[
      "budget,minimum_cm,ratio_num,ratio_den,minimax_then_total_cm,premium_cm",
      ...budgets.map(row=>row.join(","))]);
    el("exportDetail").onclick=()=>download("puerto-rico-priorities-18300.csv",[
      "origin,destination,shortest_cm,total_checks,total_cm,ratio_checks,ratio_cm,limited_checks,limited_cm",
      ...data.base.map(([s,t,d],i)=>[s,t,d,...names.flatMap(k=>byName(k)[i])].join(","))]);
  }

  function changed() {
    ui.picked=-1;
    ui.stress=false;
    render(true);
  }

  function setBudget(value) {
    if (!Number.isFinite(value)) return;
    view.budget=limit(Math.round(value),0,budgets.length-1);
    changed();
  }

  function select(i) {
    view.trip=i;
    choice();
  }

  function controls() {
    el("compare").hidden=false;
    el("compare").onclick=()=>{
      ui.mode="compare";
      changed();
    };
    for (const name of subviews) el(name).onclick=()=>{
      view.section=name;
      changed();
    };
    el("order").onchange=e=>{ view.order=e.target.value; changed(); };
    el("buy").onchange=e=>{ view.buy=e.target.value; changed(); };
    el("allowance").oninput=e=>{ view.b=Number(e.target.value); changed(); };
    el("round").oninput=e=>{ view.round=Number(e.target.value); changed(); };
    el("shareCheck").onchange=e=>inspect(Number(e.target.value));
    el("rise").onclick=()=>setBudget(639);
    el("peak").onclick=()=>setBudget(3277);
    el("anchorBudget").onclick=()=>setBudget(18300);
    el("budget").oninput=e=>setBudget(Number(e.target.value));
    el("budgetNumber").onchange=e=>{
      const value=e.target.valueAsNumber;
      setBudget(Number.isFinite(value)?value:view.budget);
    };
    const graph=el("premium");
    graph.onclick=e=>setBudget((e.offsetX-1)/(graph.clientWidth-2)*(budgets.length-1));
    const observer=new ResizeObserver(plot);
    observer.observe(graph);
    document.fonts.ready.then(plot);
    el("planFrom").onchange=el("planTo").onchange=()=>{
      select(paths.get(el("planFrom").value+"/"+el("planTo").value));
    };
    el("planSwap").onclick=()=>select(paths.get(el("planTo").value+"/"+el("planFrom").value));
    el("loses").onclick=()=>select(view.long);
    el("gains").onclick=()=>select(view.short);
    el("viewOriginal").onclick=()=>{
      ui.size="250m";
      showTrip(view.trip,true);
    };
    exports();
  }

  controls();
  return {display,render(refit) {
    if (showing("priorities")) budgetUpdate();
    else geography(showing("share")?share():extras(),refit);
    choice();
  }};
}
