/*
 * Auxiliary cross-check for 15 x 15 freestyle Gomoku, N >= 19.
 * A different construction of W6/W5, with pruning, and a fixed opening table.
 * Shares the final opening recursion with lb19_check.js.
 *
 * Usage: node lb19_crosscheck.js  (requires a modern JavaScript interpreter, no imports)
 * No read/write, remote services, game records, or precomputed tables.
 * k counts stones of Black immediately after White has played k times.
 * A pair B,h requires prior White stones to hit h whenever B is all Black.
 * Small support constraints are inherited. At size k all constraints whose
 * common point survives can be restored with one response, so those size-k
 * constraints need not participate in the next backward step.
 *
 * Geometry uses x+100*y, centred remainders, and the dihedral group.
 * Only actual black support modulo translation must fit within a 15x15 square.
 * White may use virtual off-board cells; these moves can be replaced on the
 * real board by arbitrary legal filler, counting existing fillers when needed.
 */

const clock=Date.now(),log=(...a)=>console.log([((Date.now()-clock)/1000).toFixed(2),...a]);
function index(g,k,init){if(g.has(k)) return g.get(k);let x=init();g.set(k,x);return x}
const asc=(a,b)=>a-b, sort=a=>a.sort(asc), uniq=a=>[...new Set(a)], delta=(A,B)=>A.filter(p=>!B.includes(p)), meet=(A,B)=>A.filter(p=>B.includes(p)), subset=(A,B)=>A.every(p=>B.includes(p)), comb=(A,B)=>sort(A.concat(delta(B,A))), move=(A,x)=>A.map(p=>p+x), parse=s=>s.split(',').map(Number);
const seg=(d,x)=>Array.from({length:5},(_,i)=>(i-x)*d);
function fits(B){let a=99,c=99,b=-99,d=-99;for(let p of B){let y=Math.floor((p+50)/100),x=p-y*100;a=Math.min(a,x);b=Math.max(b,x);c=Math.min(c,y);d=Math.max(d,y)}
  return b-a<=14&&d-c<=14}
function* choose(A,k,i=0){if(k===0){yield [];return}for(let j=i;j<=A.length-k;j++)for(let L of choose(A,k-1,j+1))yield[A[j],...L]}
function* subs(A,lo=2,hi=A.length){for(let k=lo;k<=hi;k++)yield*choose(A,k)}
function tr(A,d){return sort(A.map(p=>{let y=Math.floor((p+50)/100),x=p-y*100;if(d&1)x=-x;if(d&2)y=-y;return d&4?x*100+y:x+y*100}))}
function canonical(B){
  let key,trans=[];
  for(let i=0;i<8;i++){let z=tr(B,i),g=move(z,-z[0]).join();
    if(key===undefined||g<key){key=g;trans=[]}if(g===key)trans.push([i,z[0]])}
  return [key,trans];
}
function fixed(A,g){let [i,p]=g;return move(tr(A,i),-p)}
function inverse(A,g){let [i,p]=g;if(i&4)i=4|(i&1)*2|(i&2)/2;return tr(move(A,p),i)}
function view(R,B){let [s,ts]=canonical(B),H=R.get(s);return H?H.map(h=>inverse(h,ts[0])):[]}
function insert(H,h){
  if(H.some(g=>subset(g,h)))return;
  for(let i=H.length-1;i>=0;i--)if(subset(h,H[i]))H.splice(i,1);
  H.push(h);
}
function add(R,B,h){let [s,ts]=canonical(B),H=index(R,s,()=>[]);for(let g of ts)insert(H,fixed(h,g))}
function activated(R,B,strict=false){
 let H=[];for(let b of subs(B,1,B.length-(strict?1:0)))for(let h of view(R,b))insert(H,delta(h,B));return H
}
function reduce(R){
  let out=new Map;for(let s of [...R.keys()].sort((a,b)=>a.split(',').length-b.split(',').length)){
    let B=parse(s);if(!fits(B))continue;
    let F=activated(out,B,true),H=R.get(s).filter(h=>!F.some(g=>subset(g,h)));
    if(H.length)out.set(s,H)
  }
  return out;
}
function stats(R,k){
 let f={},g={};
 for(let [s,H] of R){let B=parse(s),m=B.length,n=8/canonical(B)[1].length;f[m]=(f[m]||0)+n;g[m]=(g[m]||0)+n*H.length;
  for(let h of H)if(h.some(p=>B.includes(p))||!fits(h.concat(B))&&h.some(p=>Math.abs(p%100)>30&&Math.abs(p%100)<70))throw Error('coordinate mismatch')
 }
 log('level',k,R.size,f,g)
}
function init7(){
  let R=new Map,T=[];
  for(let d of [1,100,99,101])for(let i=0;i<5;i++){
   let z=delta(seg(d,i),[0]);add(R,z,[0]);for(let y of z)T.push([delta(z,[y]),y])
  }
  for(let [[a,y],[b,z]] of choose(T,2))if(y!==z&&!a.includes(z)&&!b.includes(y))add(R,comb(a,b),[0,y,z]);
  return reduce(R)
}

function allMeet(F){return F.length?F.reduce((a,b)=>meet(a,b)):undefined}
function resolve(H,F,x){
 if(!F.length||allMeet(F).length)return;
 const memo=new Map;
 function cover(I){
   if(!I.length)return [[]];
   let key=I.join();
   if(memo.has(key))return memo.get(key);
   let A=[],p=I[0],count=F.length;
   for(let z of I){let n=F.filter(h=>!h.includes(z)).length;if(n<count){p=z;count=n}}
   for(let h of F)if(!h.includes(p))for(let v of cover(meet(I,h)))insert(A,comb(v,h))
   memo.set(key,A);return A
 }
 for(let h of F)for(let u of cover(h))insert(H,comb([x],comb(h,u)))
}
function step(R,k){
 let m=k-1,S=new Map,root=new Map,base=[],top=new Set(),seen=new Set(),X=new Map;
 for(let [s,H] of R){
   let B=parse(s);
   if(B.length<m)S.set(s,[...H]);
   else if(B.length===m)X.set(s,new Set);
   for(let x of B){
     let b=move(delta(B,[x]),-x);
     if(b.length===m){top.add(b.join());continue}
     if(root.has(b.join()))continue;
     base.push(b);
     for(let d=0;d<8;d++){
       let t=tr(b,d),q=t.join();if(!root.has(q))root.set(q,[t,H.map(h=>tr(move(h,-x),d))])
     }
   }
 }
 let lim=Math.min(m,...base.map(b=>b.length)),ix=new Map();
 for(let [b,F] of root.values())for(let t=Math.max(0,b.length+lim-m);t<b.length;t++)
   for(let a of choose(b,t))index(ix,b.length+';'+a.join(),()=>[]).push(b)
 log('index',k,lim,root.size,base.length,top.size,ix.size)
 function active(b){
   let F=[];
   for(let a of subs(b,lim,Math.min(b.length,m-1))){
    let q=root.get(a.join());if(q)for(let h of q[1])insert(F,delta(h,b))
   }
   if(b.length===m)for(let h of view(R,comb(b,[0])))insert(F,h)
   return F;
 }
 function visit(U){
   let s=U.join();if(seen.has(s))return;
   for(let i=0;i<8;i++)seen.add(tr(U,i).join());
   if(!fits(U.concat([0])))return
   let r=m-U.length,F=active(U);if(!F.length)throw Error('union without trigger');
   let J=allMeet(F);
   if(J.length<=r){
     let which=new Set;
     for(let h of F)for(let C of subs(h,J.length,Math.min(r,h.length))){
       if(!subset(J,C)||which.has(C.join()))continue;
       which.add(C.join());
       let G=F.filter(g=>subset(C,g)).map(g=>delta(g,C));
       if(allMeet(G).length)continue
       let z=comb(U,C);
       if(z.length===m){top.add(z.join());continue}
       let A=[];resolve(A,G,0);for(let h of A)add(S,z,h)
     }
   }
   for(let i=lim;i<m;i++){
     let t=Math.max(0,U.length+i-m);
     for(let a of choose(U,t))for(let b of ix.get(i+';'+a.join())||[]){
       let z=comb(U,b);if(z.length===m)top.add(z.join());else if(z.length>U.length)visit(z)
     }
   }
 }
 for(let b of base)visit(b)
 log('top',top.size,seen.size);
 S=reduce(S);stats(S,m);
 for(let s of top){
    let b=parse(s);if(!fits(b.concat([0])))continue;
    let F=active(b);if(!F.length||allMeet(F).length)continue;
    let [key,ts]=canonical(b),xx=index(X,key,()=>new Set);
    for(let g of ts)xx.add(-g[1]);
 }
 log('candidates',X.size,[...X.values()].reduce((a,b)=>a+b.size,0));
 let n=0,skip=0;
 for(let [s,XX] of X){
   let B=parse(s),small=activated(S,B,true),H=small.slice();
   for(let h of R.get(s)||[])insert(H,h)
   let C=allMeet(H),att=[];
   for(let x of XX){
     let F=active(move(B,-x)).map(g=>move(g,x));
     att.push([x,F]);
     if(C===undefined)C=uniq([x,...F.flat()]);
     C=C.filter(p=>{
       if(p===x)return true;
       let T=allMeet(F.filter(h=>!h.includes(p)));
       return T===undefined||T.length;
     })
   }
   if(C?.length){skip++;continue}
   for(let [x,F] of att)resolve(H,F,x)
   H=H.filter(h=>!small.includes(h));
   if(H.length)S.set(s,H);
   if(++n%2000===0)log('new',n,skip)
 }
 log('complete',n,skip);stats(S,m);return S;
}

// R is a map from the canonical set of black stones to its clauses.
// After White 5 we can test the clauses directly. Thereafter each node
// describes a position before White moves, without credit for old White.
function countTranslated(nodes) {
  let n=0;
  for (const s of nodes.keys()) n += 8 / canonical(parse(s))[1].length;
  return n;
}
function leaves(R) {
  const small=new Map(), four=new Set(), five=new Set(), triples=[];
  for(const [s,H] of R) {
    const a=parse(s);
    if(a.length===5) {five.add(s);continue}
    if(a.length===4) four.add(s);
    if(a.length!==4 && a.length!==3) throw Error('unexpected support size');
    for(let i=0;i<8;i++){
      const b=tr(a,i),tag=move(b,-b[0]).join();
      if(small.has(tag))continue;
      small.set(tag,H.map(f=>fixed(f,[i,b[0]])));
      if(a.length===3) {
        triples.push(parse(tag));
        const common=allMeet(small.get(tag));
        if(!common.length)throw Error('triple with no reply');
        four.add(canonical([...parse(tag),common[0]])[0]);
      }
    }
  }
  for(const a of triples) for(const b of triples)
    for(const x of a) for(const y of b) {
      const u=comb(a,move(b,x-y));
      if(u.length===4)four.add(canonical(u)[0]);
      if(u.length===5)five.add(canonical(u)[0]);
    }
  const bad=new Map();
  function test(s) {
    if(bad.has(s))return;
    const a=parse(s), F=[];
    if(!fits(a))return;
    for(let i=1;i<31;i++) {
      const b=[];
      for(let j=0;j<5;j++) if(i&(1<<j))b.push(a[j]);
      if(b.length<3)continue;
      const L=small.get(move(b,-b[0]).join());
      if(L)for(const h of L)insert(F,delta(move(h,b[0]),a));
    }
    for(const h of R.get(s)||[])insert(F,h);
    if(F.length&&!allMeet(F).length) bad.set(s,{F:F.sort((a,b)=>a.length-b.length)});
  }
  log('4/5 seeds',four.size,five.size);
  for(const s of five)test(s);
  for(const s of four) {
    const a=parse(s);
    const Y=a.map(z=>Math.floor((z+50)/100)), X=a.map((z,i)=>z-100*Y[i]);
    for(let x=Math.max(...X)-14;x<=Math.min(...X)+14;x++)
      for(let y=Math.max(...Y)-14;y<=Math.min(...Y)+14;y++)
        if(!a.includes(x+100*y)) test(canonical([...a,x+100*y])[0]);
  }
  log('five, retained (D4 / translation)',bad.size,countTranslated(bad));
  return bad;
}
// Return null for success. On failure return a set C that any extra
// collection of earlier White stones turning failure into success must hit.
function failure(node,W) {
    if (node.empty && !W.some(p=>node.empty.includes(p))) return node.empty;
    if (node.F) {
        let I;
        const U = [];
        for (const h of node.F) if (!W.some(p=>h.includes(p))) {
            U.push(...h);
            I = I===undefined ? h : meet(I,h);
            if (!I.length) return [...new Set(U)];
        }
        return null;
    }
    // Cache queries with one or two earlier White stones at W3 or W4.
    if (W.length===1 || W.length===2) {
        const key = sort(W.slice()).join();
        if (!node.cache) node.cache = new Map();
        if (node.cache.has(key)) return node.cache.get(key);
        const result = branches(node,W);
        if (node.cache.size<256) node.cache.set(key,result);
        return result;
    }
    return branches(node,W);
}
function branches(node,W) {
    // Find a continuation beating a pass. A successful move must stop it.
    for (const e of node.edges) {
        if (W.includes(e.x)) continue;
        const C = failure(e.ch,inverse(W,e.g));
        if (C===null) continue;
        const options = [e.x,...fixed(C,e.g)], reason = new Set(options);
        // Choose one response BEFORE checking the possible Black moves.
        moves: for (const y of options) {
            if (W.includes(y)) throw Error("occupied White candidate");
            const V = W.concat(y);
            for (const a of node.edges) {
                if (V.includes(a.x)) continue;
                const F = failure(a.ch,inverse(V,a.g));
                if (F===null) continue;
                reason.add(a.x);
                for (const p of fixed(F,a.g)) reason.add(p);
                continue moves;
            }
            return null;
        }
        return [...reason];
    }
    return null;
}
// Delete each possible last Black stone, recording every symmetry that
// sends its parent into the canonical frame, including orientation ties.
function previous(B,k) {
    const P = new Map(), bad = new Map();
    for (const [s,ch] of B) {
        const a = parse(s);
        if (!ch.empty) ch.empty = failure(ch,[]);
        if (!ch.empty) throw Error("inconsistent retained node");
        for (const x of a) {
            const [t,T] = canonical(delta(a,[x]));
            const E = index(P,t,()=>({edges:[]})).edges;
            for (const g of T) {
                const p = fixed([x],g)[0];
                if (!E.some(e=>e.x===p)) E.push({x:p,g,ch});
            }
        }
    }
    for (const [s,node] of P) {
        node.edges.sort((a,b)=>a.ch.empty.length-b.ch.empty.length);
        node.empty = failure(node,[]);
        if (node.empty!==null) bad.set(s,node);
        else if(k===1) policy(node);
    }
    log("W"+k+" parents and retained (D4 / translation)",
        P.size,countTranslated(P),bad.size,countTranslated(bad));
    return bad;
}

let checked = 0;
function policy(root) {
   const w1=1-100;
   if(root.edges.length!==8)throw Error("adjacency coverage");
   for(const a of root.edges) {
      const x=a.x;
      if(x===w1)continue;
      if(![-101,-100,-99,-1,1,99,100,101].includes(x))throw Error("remote support");
      const verify=y=>{
         const W=inverse([w1,y],a.g);
         if ([x,w1,0].includes(y))throw Error("bad placement");
         for(const e of a.ch.edges) {
            if(W.includes(e.x))continue;
            if(failure(e.ch,inverse(W,e.g))!==null)return false;
         }
         return true;
      };
      const y=(x===-w1?100:2*x);
      const passed=verify(y); log("fixed",x,y,passed);
      if(!passed)throw Error("policy mismatch");
      ++checked;
      if(x===-w1)log("also test doubling the exceptional move",verify(2*x));
   }
}
let R=init7();
stats(R,7);
R=step(step(R,7),6);
let B=leaves(R);
R=null;
for(let k=4;k>0&&B.size;k--)B=previous(B,k);
if(B.size || checked!==7) throw Error("not covered");
log("PASS: the alternate construction and all seven adjacent replies passed.");

