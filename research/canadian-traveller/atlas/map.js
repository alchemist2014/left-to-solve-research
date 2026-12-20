"use strict";

// Display units are locally projected metres. Never compute a cost in pixels.
function trace(line, path, start=0, count=line.length/2-1) {
  path.moveTo(line[2*start],line[2*start+1]);
  for (let j=start+1; j<=start+count; j++) path.lineTo(line[2*j],line[2*j+1]);
}

function asPath(paths) {
  const p = new Path2D();
  for (const line of paths) trace(line,p);
  return p;
}

function bounds(lines) {
  let xmin=Infinity, ymin=Infinity, xmax=-Infinity, ymax=-Infinity;
  for (const line of lines) {
    for (let i=0; i<line.length; i+=2) {
      xmin=Math.min(xmin,line[i]); xmax=Math.max(xmax,line[i]);
      ymin=Math.min(ymin,line[i+1]); ymax=Math.max(ymax,line[i+1]);
    }
  }
  return {xmin,ymin,xmax,ymax,x:(xmin+xmax)/2,y:(ymin+ymax)/2,
          width:xmax-xmin,height:ymax-ymin};
}

function maskStroke(c,path,color,width) {
  c.strokeStyle=color;
  c.lineWidth=width;
  c.stroke(path);
}

function outlineText(c,text,x,y,fill,halo,stroke=4) {
  c.strokeStyle=halo;
  c.lineWidth=stroke;
  c.strokeText(text,x,y);
  c.fillStyle=fill;
  c.fillText(text,x,y);
}

function segmentLine(data,r) {
  const [e,start,n]=r;
  return (data.geo[e] || data.study.extraGeo[e]).slice(2*start,2*(start+n+1));
}

function anchor(data,r) {
  const line=segmentLine(data,r);
  const lengths=[];
  let sum=0;
  for (let i=2; i<line.length; i+=2) {
    const w=Math.hypot(line[i]-line[i-2],line[i+1]-line[i-1]);
    lengths.push(w);
    sum+=w;
  }
  let left=sum/2;
  for (let i=0; i<lengths.length; i++) {
    const w=lengths[i];
    if (w>0 && left<=w) {
      const x=line[2*i], y=line[2*i+1];
      return [x+(line[2*i+2]-x)*(left/w),y+(line[2*i+3]-y)*(left/w)];
    }
    left-=w;
  }
  return [line[0],line[1]];
}

function detailMap(canvas,line) {
  const c=canvas.getContext("2d");
  const b=bounds([line]), w=canvas.width, h=canvas.height;
  const scale=Math.min((w-70)/Math.max(b.width,1),(h-50)/Math.max(b.height,1));
  c.clearRect(0,0,w,h);
  c.save();
  c.translate(w/2,h/2);
  c.scale(scale,scale);
  c.translate(-b.x,-b.y);
  c.lineCap=c.lineJoin="round";
  const p=asPath([line]);
  maskStroke(c,p,"#714500",12/scale);
  maskStroke(c,p,"#f7af2e",7/scale);
  for (let i=0; i<line.length; i+=2) {
    const end=i===0 || i===line.length-2;
    c.beginPath();
    c.arc(line[i],line[i+1],(end ? 10 : 6)/scale,0,2*Math.PI);
    c.fillStyle=end ? "#123249" : "white";
    c.fill();
    c.strokeStyle="#123249"; c.lineWidth=2/scale;
    c.stroke();
  }
  c.restore();
}

const limit=(value,lo,hi)=>Math.max(lo,Math.min(value,hi));

function placeBadges(points,closure,controls,w,h) {
  const dist=([x,y],[u,v])=>Math.hypot(x-u,y-v);
  const ok=([x,y],r)=>x>=r && x<=w-r && y>=r && y<=h-r &&
    controls.every(([a,b,c,d])=>x<a-r || x>c+r || y<b-r || y>d+r);
  const centers=[];
  let good=!closure || ok(closure,13);
  for (const [i,[x,y]] of points.entries()) {
    const sign=i===0?-1:1;
    let choice;
    for (let radius=19; !choice && radius<97; radius+=10) {
      for (const k of [0,4,2,6,1,7,3,5]) {
        const a=Math.PI*k/4;
        const p=[x+radius*Math.sin(a),y+sign*radius*Math.cos(a)];
        if (!ok(p,15) || (closure && dist(p,closure)<27)) continue;
        if (centers.some(b=>dist(b,p)<28) || points.some(b=>dist(b,p)<17)) continue;
        choice=p;
        break;
      }
    }
    if (!choice) good=false;
    centers.push(choice || [x,y+19*sign]);
  }
  return {centers,good};
}

class IslandMap {
  constructor(canvas, data, pick) {
    this.canvas=canvas;
    this.data=data;
    this.pick=pick;
    this.tip=document.getElementById("tip");
    this.land=asPath(data.coast);
    this.fixed=bounds([data.coast[0]]);
    this.streets=data.streets.map(asPath);
    this.all=asPath(Object.values(data.geo));
    this.view={x:this.fixed.x,y:this.fixed.y,z:1};
    this.markers=[];
    this.actions();
    this.obs=new ResizeObserver(()=>{ if (this.scene) this.reset(true); });
    this.obs.observe(this.canvas);
  }

  route(code) {
    const lines=[];
    for (const part of this.data.paths[code]) {
      for (const edge of this.data.chunks[part]) lines.push(this.data.geo[edge]);
    }
    return lines;
  }

  setScene(scene,refit) {
    this.markers=[];
    this.scene=scene;
    this.tip.hidden=true;
    const {record,plan,base}=scene;
    this.checks=(record ? record[2] : plan.reports.map((_,i)=>i)).map(i=>({
      i, r:plan.reports[i], xy:anchor(this.data,plan.reports[i])
    }));
    this.box=this.fixed;
    if (record) {
      const planned=this.route(record[1]);
      const direct=this.route(base[3]);
      this.box=bounds([...planned,...direct]);
      this.clear=asPath(planned);
      this.short=asPath(direct);
    }
    if (refit || this.automatic) this.reset(true);
    else this.draw();
  }

  dimensions() {
    const w=this.canvas.clientWidth, h=this.canvas.clientHeight;
    const phone=window.matchMedia("(max-width: 650px)").matches;
    if (this.scene.record) {
      const left=17, right=w-(phone?17:74);
      const top=document.getElementById("legend").offsetHeight+(phone?26:34);
      const bottom=h-(phone?82:69);
      const spanW=right-left, spanH=Math.max(35,bottom-top);
      const unit=Math.min(spanW/this.fixed.width,spanH/this.fixed.height);
      return {w,h,cx:(left+right)/2,cy:(top+bottom)/2,unit,spanW,spanH,phone};
    }
    const cx=w/2, cy=h/2+(phone ? -2 : 3);
    const spanW=w-(phone ? 21 : 106), spanH=h-(phone ? 127 : 91);
    const unit=Math.min(spanW/this.fixed.width,spanH/this.fixed.height);
    return {w,h,cx,cy,unit,spanW,spanH,phone};
  }

  reset(inspect=false) {
    this.automatic=true;
    if (!this.canvas.clientWidth || !this.canvas.clientHeight) return;
    const {unit,w,spanW,spanH,phone}=this.dimensions();
    if (!unit) return;
    const b=this.box;
    let z=this.scene.record ?
        limit(.99*Math.min(spanW/Math.max(b.width,1),spanH/Math.max(b.height,1))/unit,1,500)
        : 1;
    this.view={x:z===1 ? this.fixed.x : b.x,y:z===1 ? this.fixed.y : b.y,z};
    if (inspect && this.scene.picked>=0) {
      const [u,v]=this.checks[this.scene.picked].xy;
      z=12;
      this.view={x:u+(phone ? 0 : Math.min(220,w*.24))/(unit*z),y:v,z};
    }
    this.draw();
  }

  move(factor,dx=0,dy=0) {
    this.automatic=false;
    this.tip.hidden=true;
    const b=this.fixed, {unit}=this.dimensions(), v=this.view;
    v.x=limit(v.x-dx/(unit*v.z),b.xmin-4800,b.xmax+4800);
    v.y=limit(v.y-dy/(unit*v.z),b.ymin-4800,b.ymax+4800);
    v.z=limit(v.z*factor,1,700);
    if (v.z===1) { v.x=b.x; v.y=b.y; }
    this.draw();
  }

  draw() {
    if (this.frame) return;
    this.frame=requestAnimationFrame(()=>{
      this.frame=null;
      const {w,h,unit,cx,cy,phone}=this.dimensions();
      if (!w || !h) return;
      const board=this.canvas;
      const density=Math.min(2,window.devicePixelRatio || 1);
      const width=Math.round(w*density), height=Math.round(h*density);
      if (board.width!==width || board.height!==height) {
        board.width=width; board.height=height;
      }
      const c=board.getContext("2d",{alpha:false});
      const {x,y,z}=this.view, scale=unit*z;
      const project=([u,v])=>[cx+(u-x)*scale,cy+(v-y)*scale];
      c.setTransform(density,0,0,density,0,0);
      c.lineJoin=c.lineCap="round";
      c.fillStyle="#d4edf3"; c.fillRect(0,0,w,h);
      c.save();
      c.translate(cx,cy); c.scale(scale,scale); c.translate(-x,-y);
      this.ground(c,scale,z,phone);
      c.restore();
      this.keys(c,project,phone,w,h,z,scale);
      this.mark(c,project,phone,w,h,z);
      board.style.touchAction=z>1.05 ? "none" : "pan-y";
      document.getElementById("zoomIn").disabled=z>=700;
      document.getElementById("zoomOut").disabled=z<=1;
    });
  }

  ground(c,scale,z,phone) {
    const {record,picked,stress}=this.scene;
    const width=(phone ? .74 : 1)*Math.min(1.65,z**.13);
    c.fillStyle="#f9fbf5";
    c.fill(this.land);
    maskStroke(c,this.land,"#80b2c0",1/scale);
    if (z>1.6 || !phone) maskStroke(c,this.streets[0],"#cadcd3",.66*width/scale);
    maskStroke(c,this.streets[1],"#aac2bd",1.2*width/scale);
    maskStroke(c,this.all,record ? "#c0d0cc" : "#8eaeb4",.79*width/scale);
    if (record) {
      maskStroke(c,this.clear,"#fff",8*width/scale);
      maskStroke(c,this.clear,"#005bd7",5.4*width/scale);
      c.setLineDash([5*width/scale,6*width/scale]);
      maskStroke(c,this.short,"#fff",4.2*width/scale);
      maskStroke(c,this.short,"#83295c",2.6*width/scale);
      c.setLineDash([]);
      if (stress && record[3].length) {
        const [e,j]=record[3];
        maskStroke(c,asPath([segmentLine(this.data,[e,j,1])]),"#a51c25",6/scale);
      }
    }
    for (const {r,i} of this.checks) {
      const path=asPath([segmentLine(this.data,r)]);
      const active=picked===i;
      if (active || z>4) {
        maskStroke(c,path,active ? "#0052bf" : "#844209",(active ? 10 : 5)/scale);
        maskStroke(c,path,"#f5b53a",(active ? 5.5 : 3)/scale);
      }
    }
  }

  keys(c,project,phone,w,h,z,scale) {
    c.save();
    const {record,language}=this.scene;
    c.textAlign="center";
    if (z===1) {
      c.font=(phone ? "italic 11px" : "italic 14px")+" Georgia,serif";
      c.fillStyle="#437985";
      c.fillText(language==="es"?"Mar Caribe":"Caribbean Sea",w/2,h-(phone?43:25));
      if (w>1140) c.fillText(language==="es"?"Océano Atlántico":"Atlantic Ocean",w*.62,34);
    }
    const budget=phone ? 69 : 97;
    const magnitude=10**Math.floor(Math.log10(budget/scale));
    const length=[5,2,1].find(n=>n*magnitude*scale<=budget)*magnitude;
    const lineY=h-(phone?15:21);
    c.font="900 12px Atlas,Lato,sans-serif";
    c.textAlign="left";
    const label=length>=1000 ? length/1000+" km" : length+" m";
    c.beginPath();
    c.moveTo(18,lineY-5); c.lineTo(18,lineY);
    c.lineTo(18+length*scale,lineY); c.lineTo(18+length*scale,lineY-5);
    c.lineWidth=4.5; c.strokeStyle="#fff"; c.stroke();
    c.lineWidth=1.75; c.strokeStyle="#123249"; c.stroke();
    outlineText(c,label,18,lineY-9,"#123249","#f9fbf5",3);
    if (!record) {
      const size=phone ? 2.8 : 4;
      for (const coords of Object.values(this.data.xy)) {
        const [x,y]=project(coords);
        c.lineWidth=phone ? 1.3 : 1.8;
        c.fillStyle="#fff"; c.fillRect(x-size,y-size,2*size,2*size);
        c.strokeStyle="#123249"; c.strokeRect(x-size,y-size,2*size,2*size);
      }
    }
    c.restore();
  }

  mark(c,project,phone,w,h,z) {
    const {base,record,stress,picked}=this.scene;
    const points=[];
    const visible=(x,y)=>x>=-12 && x<=w+12 && y>=-12 && y<=h+12;
    for (const {i,xy} of this.checks) {
      const [x,y]=project(xy);
      if (visible(x,y)) points.push({x,y,i});
    }
    this.markers=points;
    const pointSize=phone ? 3.4 : 4.9;
    for (const {x,y,i} of points) {
      c.beginPath();
      const group=this.scene.plan.role?.[i];
      const r=pointSize+(z>3 ? 1.7 : 0);
      if (group==="new") {
        c.moveTo(x,y-r-4);
        c.lineTo(x+r+4,y); c.lineTo(x,y+r+4); c.lineTo(x-r-4,y);
        c.closePath();
      } else if (group==="prior") {
        c.moveTo(x,y-r-4);
        c.lineTo(x+r+3,y+r+2); c.lineTo(x-r-3,y+r+2);
        c.closePath();
      } else c.arc(x,y,r,0,Math.PI*2);
      c.lineWidth=phone ? 1.15 : 1.6;
      c.fillStyle=picked===i ? "#fff" :
        (group==="new" ? "#82205c" : group==="prior" ? "#0052bf" : "#f8b436");
      c.fill();
      c.strokeStyle=group ? (picked===i?"#123249":"#fff") : "#7b3d05";
      c.stroke();
    }
    if (picked>=0) {
      const [x,y]=project(this.checks[picked].xy);
      for (const [color,radius] of [["white",16],["#0052bf",13]]) {
        c.beginPath(); c.arc(x,y,radius,0,Math.PI*2);
        c.lineWidth=3; c.strokeStyle=color; c.stroke();
      }
    }
    if (!record) return this.names(c,project,phone,w,h,z);
    const endpoints=base.slice(0,2).map(id=>project(this.data.xy[id]));
    let closure=null;
    if (stress && record[3].length) {
      const [e,j]=record[3];
      closure=project(anchor(this.data,[e,j,1]));
    }
    const main=this.canvas.getBoundingClientRect();
    const controls=[".legend",".zoom",".attribution"].map(sel=>{
      const box=document.querySelector(sel).getBoundingClientRect();
      return [box.left-main.left,box.top-main.top,box.right-main.left,box.bottom-main.top];
    });
    controls.push([0,h-55,120,h]);
    const {centers,good}=placeBadges(endpoints,closure,controls,w,h);
    this.fitted=good;
    this.badges(c,endpoints,centers,closure);
    if (closure) {
      const [x,y]=closure;
      c.save();
      c.translate(x,y); c.rotate(Math.PI/4);
      c.lineWidth=2.5; c.strokeStyle="#fff"; c.fillStyle="#a51c25";
      c.fillRect(-8,-8,16,16); c.strokeRect(-8,-8,16,16);
      c.beginPath(); c.moveTo(-4,0); c.lineTo(4,0); c.moveTo(0,-4); c.lineTo(0,4);
      c.stroke(); c.restore();
    }
  }

  badges(c,endpoints,centers,closure) {
    c.save(); c.textAlign="center"; c.textBaseline="middle";
    for (const [idx,[x,y]] of endpoints.entries()) {
      const [u,v]=centers[idx];
      c.fillStyle="#123249"; c.strokeStyle="#123249"; c.lineWidth=2;
      c.beginPath(); c.moveTo(x,y); c.lineTo(u,v); c.stroke();
      c.strokeStyle="#fff";
      c.beginPath(); c.arc(u,v,12,0,Math.PI*2); c.fill(); c.stroke();
      if (!closure || Math.hypot(closure[0]-x,closure[1]-y)>12) {
        c.beginPath(); c.arc(x,y,4,0,Math.PI*2); c.fill(); c.stroke();
      }
      c.font="900 14px Atlas,Lato,sans-serif"; c.fillStyle="white";
      c.fillText(idx===0 ? "A" : "B",u,v);
    }
    c.restore();
  }

  names(c,project,phone,w,h,z) {
    c.save();
    const cities=phone ? [45517,34536,29208,25728,16657] :
      [34536,45517,29208,25728,16657,3594,1306,50955,20935,32527,24009,24136,50861,17512,60892];
    const extra=z>2 ? Object.keys(this.data.names).map(Number) : [];
    c.font="900 "+(phone?11:13)+"px Atlas,Lato,sans-serif";
    c.textBaseline="middle";
    c.textAlign="center";
    const used=[],shown=new Set();
    for (const id of new Set([...cities,...extra])) {
      const name=this.data.names[id].replace(" Pueblo","").split(" / ")[0];
      if (shown.has(name)) continue;
      const [x,y]=project(this.data.xy[id]);
      if (x<0 || y<0 || x>w || y>h) continue;
      const half=c.measureText(name).width/2, pad=phone ? 12 : 19;
      const bottom=y>h*.54;
      const near=x<w*.10 ? 1 : (x>w*.9 ? -1 : 0);
      const tooNear=(u,v)=>used.some(([a,b,r])=>Math.abs(a-u)<r+half+7&&Math.abs(b-v)<19);
      const offsets=[[0,bottom ? pad : -pad],[0,bottom ? -pad : pad],
                     [(near || 1)*(half+11),3],[-(near || 1)*(half+11),-4]];
      for (const [dx,dy] of offsets) {
        const u=limit(x+dx,half+7,w-half-9), v=y+dy;
        if (v<37 || v>h-(phone?58:20) || tooNear(u,v) ||
            (v<61 && u<305 && !phone) || (v<149 && u+half>w-58 && !phone)) continue;
        if (this.markers.some(m=>Math.abs(m.x-u)<half+5 && Math.abs(m.y-v)<12)) continue;
        outlineText(c,name,u,v,"#23475d","#ffffffed",3.6);
        used.push([u,v,half]); shown.add(name);
        break;
      }
    }
    c.restore();
  }

  hover(x,y,tap=false) {
    const {plan,record,language}=this.scene;
    let best=null, d=tap ? 18 : 11;
    for (let j=this.markers.length-1; j>=0; --j) {
      const m=this.markers[j];
      const q=Math.hypot(x-m.x,y-m.y);
      if (q<d) { best=m; d=q; }
    }
    this.tip.hidden=!best;
    this.canvas.style.cursor=best ? (record ? "help" : "pointer") : "grab";
    if (!best) return;
    const id=best.i, len=(plan.reports[id][3]/100).toFixed(2);
    this.tip.textContent=(language==="es" ? "Consulta " : "Check ")+(id+1)+" · "+len+" m";
    this.tip.style.left=limit(x+9,4,this.canvas.clientWidth-this.tip.offsetWidth-4)+"px";
    this.tip.style.top=Math.max(6,y-this.tip.offsetHeight-10)+"px";
    if (tap && !record) this.pick(id);
  }

  actions() {
    const canvas=this.canvas;
    let drag=null;
    canvas.addEventListener("pointerdown",e=>{
      if (!e.isPrimary || e.button!==0) return;
      drag={x:e.clientX,y:e.clientY,moved:false};
      canvas.setPointerCapture(e.pointerId);
    });
    canvas.addEventListener("pointermove",e=>{
      if (!e.isPrimary) return;
      if (!drag) return this.hover(e.offsetX,e.offsetY);
      const dx=e.clientX-drag.x, dy=e.clientY-drag.y;
      if (drag.moved || Math.hypot(dx,dy)>5) {
        this.move(1,dx,dy);
        drag={x:e.clientX,y:e.clientY,moved:true};
      }
    });
    canvas.addEventListener("pointerup",e=>{
      if (!e.isPrimary) return;
      if (drag && !drag.moved) this.hover(e.offsetX,e.offsetY,true);
      drag=null;
    });
    canvas.addEventListener("pointercancel",()=>{ drag=null; });
    canvas.addEventListener("pointerleave",()=>{ this.tip.hidden=true; });
    canvas.addEventListener("keydown",e=>{
      const action={"+":[1.8],"=":[1.8],"-":[1/1.8],ArrowUp:[1,0,55],ArrowDown:[1,0,-55],
                    ArrowLeft:[1,55,0],ArrowRight:[1,-55,0]}[e.key];
      if (e.key==="Home") this.reset();
      else if (action) this.move(...action);
      else return;
      e.preventDefault();
    });
    document.getElementById("zoomIn").onclick=()=>this.move(1.9);
    document.getElementById("zoomOut").onclick=()=>this.move(1/1.9);
    document.getElementById("reset").onclick=()=>this.reset();
  }
}
