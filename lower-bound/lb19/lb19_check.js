"use strict";
// Lower bound N >= 19 for 15 by 15 freestyle Gomoku.
// Run with "node lb19_check.js". No imports, input, or stored certificates.
// A clause (A,h) says that if A is Black, some point of h must be White.
// All stored families are closed under translations and square symmetries.

const N = 256;
const num = (a,b) => a - b;
const sort = a => a.sort(num);
const parse = s => s.split(",").map(Number);
const move = (a,x) => a.map(p => p+x);
const delta = (a,b) => a.filter(p => !b.includes(p));
const meet = (a,b) => a.filter(p => b.includes(p));
const comb = (a,b) => sort(a.concat(delta(b,a)));
const subset = (a,b) => a.every(p => b.includes(p));
const log = (...a) => console.log(...a);
const xOf = p => p - N * Math.round(p/N);
const yOf = p => Math.round(p/N);
function fits(B) {
    const X = B.map(xOf), Y = B.map(yOf);
    return Math.max(...X)-Math.min(...X) <= 14 && Math.max(...Y)-Math.min(...Y) <= 14;
}
function get(map,k,init) {
    if (!map.has(k)) map.set(k,init());
    return map.get(k);
}
function subsets(A,lo,hi,fn) {
    for (let mask=1; mask<(1<<A.length); mask++) {
        const q = [];
        for (let j=0; j<A.length; j++) if (mask & (1<<j)) q.push(A[j]);
        if (lo<=q.length && q.length<=hi) fn(q);
    }
}
function tr(A,d) {
    return sort(A.map(p => {
        let x = xOf(p), y = yOf(p);
        if (Math.abs(x)>80 || Math.abs(y)>80) throw Error("coordinate range");
        if (d&1) x = -x;
        if (d&2) y = -y;
        return d&4 ? y+N*x : x+N*y;
    }));
}
// Each pair g=(d,p) describes the map z -> d(z)-p. Keep all ties.
function canonical(A,translate=true) {
    let key, trans = [];
    for (let d=0; d<8; d++) {
        const a = tr(A,d), p = translate ? a[0] : 0, k = move(a,-p).join();
        if (key===undefined || k<key) { key = k; trans = []; }
        if (k===key) trans.push([d,p]);
    }
    return [key,trans];
}
function fixed(A,[d,p]) { return move(tr(A,d),-p); }
function inverse(A,[d,p]) { return tr(move(A,p),[0,1,2,3,4,6,5,7][d]); }
function insert(H,h) {
    if (H.some(g => subset(g,h))) return;
    for (let i=H.length-1; i>=0; i--) if (subset(h,H[i])) H.splice(i,1);
    H.push(h);
}
function add(R,A,h) {
    if (!fits(A)) return;
    const [s,maps] = canonical(A), H = get(R,s,()=>[]);
    for (const g of maps) insert(H,fixed(h,g));
}
// Expand the stored representatives to translation classes. Each stabilizer
// has already acted on the clauses in add().
function expand(R,limit) {
    const all = new Map();
    for (const [s,H] of R) {
        const a = parse(s);
        if (a.length>limit) continue;
        for (let d=0; d<8; d++) {
            const b = tr(a,d), tag = move(b,-b[0]).join();
            if (!all.has(tag)) all.set(tag,H.map(h => fixed(h,[d,b[0]])));
        }
    }
    return all;
}
function smaller(all,A) {
    const F = [];
    subsets(A,3,A.length-1,b => {
        const L = all.get(move(b,-b[0]).join());
        if (L) for (const h of L) insert(F,delta(move(h,b[0]),A));
    });
    return F;
}
function compact(R,limit) {
    const all = expand(R,limit-1), out = new Map();
    for (const [s,H] of R) {
        const a = parse(s), small = smaller(all,a);
        const L = H.filter(h => !small.some(g => subset(g,h)));
        if (L.length) out.set(s,L);
    }
    return out;
}
function report(R,k) {
    const cnt = new Map();
    for (const [s,H] of R) {
        const a = parse(s), size = 8/canonical(a)[1].length;
        const v = get(cnt,a.length,()=>[0,0]);
        v[0] += size;
        v[1] += H.length*size;
        if (a.length<3 || a.length>k || !fits(a) || H.some(h=>meet(h,a).length))
            throw Error("bad clause");
    }
    log("W"+k+" supports and clauses by size (translation only)",Object.fromEntries(cnt));
}
// Two families of terminal clauses at White 7. The shared gap is at 0.
function initial() {
    const R = new Map(), triples = [];
    for (const d of [1,N,N-1,N+1]) for (let i=0; i<5; i++) {
        const four = [0,1,2,3,4].filter(j => j!==i).map(j => (j-i)*d);
        add(R,four,[0]);
        for (const y of four) triples.push([delta(four,[y]),y]);
    }
    for (const [a,y] of triples) for (const [b,z] of triples)
        if (y!==z && !a.includes(z) && !b.includes(y))
            add(R,comb(a,b),[0,y,z]);
    return compact(R,7);
}
// Root at the next Black move. A rooted support determines the original
// translation class uniquely, by adding 0 back to the support.
function rootIndex(R,m) {
    const D = new Map();
    for (const [s,H] of expand(R,m+1)) {
        const a = parse(s);
        for (const x of a) {
            const b = move(delta(a,[x]),-x);
            if (b.length<2 || b.length>m || D.has(b.join())) throw Error("root");
            D.set(b.join(),H.map(h => move(h,-x)));
        }
    }
    return D;
}
// Generate all unions of rooted supports. Start with a largest constituent.
// When |U|=k, a support b can be added only if it contains an r-subset
// of U, r=max(0,k+|b|-m). Multiple matches do no harm.
function unions(D,m) {
    const layer = Array.from({length:m+1},()=>new Set());
    const index = Array.from({length:m},()=>new Map());
    for (const s of D.keys()) {
        const b = parse(s);
        layer[b.length].add(canonical(b,false)[0]);
        for (let k=b.length; k<m; k++) {
            const r = Math.max(0,k+b.length-m);
            const record = a => get(index[k],a.join(),()=>[]).push(b);
            if (r) subsets(b,r,r,record);
            else record([]);
        }
    }
    for (let k=2; k<m; k++) for (const s of layer[k]) {
        const u = parse(s);
        function extend(a) {
            for (const b of index[k].get(a.join()) || []) {
                if (subset(b,u)) continue;
                const v = comb(b,u);
                if (v.length>m) throw Error("union overflow");
                if (fits(v.concat(0))) layer[v.length].add(canonical(v,false)[0]);
            }
        }
        extend([]);
        subsets(u,1,k-1,extend);
    }
    return layer;
}
// For each nonempty subfamily compute its intersection I and union V.
// Emit (I,V minus I) when all of I could be extra Black stones.
function witnesses(F,r,emit) {
    if (r===0) {
        if (F.reduce(meet).length) return;
        const done = [];
        function visit(I,V) {
            if (done.some(f => subset(f,V))) return;
            if (!I.length) { insert(done,V); return; }
            for (const f of F)
                if (!f.includes(I[0])) visit(meet(I,f),comb(V,f));
        }
        for (const f of F) visit(f,f);
        for (const v of done) emit([],v);
        return;
    }
    const groups = new Map();
    for (const f of F) {
        const todo = [[f,f]];
        for (const [s,sets] of groups) {
            const I = s==="" ? [] : parse(s);
            if (!subset(I,f)) for (const V of sets) todo.push([meet(I,f),comb(V,f)]);
        }
        for (const [i,v] of todo) insert(get(groups,i.join(),()=>[]),v);
    }
    for (const [s,sets] of groups) {
        const i = s==="" ? [] : parse(s);
        if (i.length<=r) for (const v of sets) emit(i,delta(v,i));
    }
}
function step(R,m) {
    const D = rootIndex(R,m), layers = unions(D,m), S = new Map();
    for (const [s,H] of R) if (parse(s).length<=m) S.set(s,H.slice());
    log("Rooted unions for W"+m,layers.map(a=>a.size));
    for (let k=2; k<=m; k++) for (const s of layers[k]) {
        const u = parse(s), F = [];
        subsets(u,2,k,b=>{
            for (const h of D.get(b.join()) || []) insert(F,delta(h,u));
        });
        if (!F.length) throw Error("no trigger");
        witnesses(F,m-k,(i,d)=>{
            const z = comb(u,i);
            if (fits(z.concat(0))) add(S,z,d.concat(0));
        });
    }
    return compact(S,m);
}

// With five Black stones, every difficult set contains a full support,
// an activated four, at least two triples, or a triple with a blocked
// common response. Return the exact demand families of the failures.
function countTranslated(B) {
    let n = 0;
    for (const s of B.keys()) n += 8/canonical(parse(s))[1].length;
    return n;
}
function leaves(R) {
    const small = expand(R,4), triples = [], four = new Set(), five = new Set();
    for (const s of R.keys()) {
        const a = parse(s);
        if (a.length===5) five.add(s);
        else if (a.length===4) four.add(s);
        else if (a.length!==3) throw Error("unexpected support");
    }
    for (const [s,H] of small) {
        const a = parse(s);
        if (a.length!==3) continue;
        triples.push(a);
        const common = H.reduce(meet);
        if (!common.length) throw Error("triple without a common point");
        four.add(canonical(a.concat(common[0]))[0]);
    }
    for (const a of triples) for (const b of triples)
        for (const x of a) for (const y of b) {
            const u = comb(a,move(b,x-y));
            if (u.length===4) four.add(canonical(u)[0]);
            if (u.length===5) five.add(canonical(u)[0]);
        }
    const bad = new Map(), seen = new Set();
    function test(s) {
        if (seen.has(s)) return;
        seen.add(s);
        const a = parse(s);
        if (!fits(a)) return;
        const F = smaller(small,a);
        for (const h of R.get(s)||[]) insert(F,h);
        if (F.length && !F.reduce(meet).length)
            bad.set(s,{F:F.sort((a,b)=>a.length-b.length)});
    }
    for (const s of five) test(s);
    for (const s of four) {
        const a = parse(s), X = a.map(xOf), Y = a.map(yOf);
        for (let x=Math.max(...X)-14; x<=Math.min(...X)+14; x++)
            for (let y=Math.max(...Y)-14; y<=Math.min(...Y)+14; y++)
                if (!a.includes(x+N*y)) test(canonical(a.concat(x+N*y))[0]);
    }
    log("W5 seeds of size 4 and 5",four.size,five.size);
    log("W5 tested, retained, retained up to translation",seen.size,bad.size,countTranslated(bad));
    return bad;
}

// Null denotes success. On failure return a set of points meeting every
// collection of extra prior White stones that could turn it into success.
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
function branches(node,W,record) {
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
            if (record) record(y);
            return null;
        }
        return [...reason];
    }
    if (record) record(null);
    return null;
}
// Recover a short opening table by replaying the successful root test.
// Only pairs that actually require an earlier white stone are listed.
function opening(node) {
    const xy = p => p===null ? "pass" : [xOf(p),yOf(p)];
    let first;
    if (branches(node,[],p=>{first=p;})!==null) throw Error("root replay");
    log("B1 at [0,0], W1",xy(first));
    const W = first===null ? [] : [first];
    for (const e of node.edges) {
        if (W.includes(e.x)) continue;
        let second;
        if (branches(e.ch,inverse(W,e.g),p=>{second=p;})!==null)
            throw Error("second move replay");
        const reply = second===null ? null : fixed([second],e.g)[0];
        if (reply!==null && [0,e.x,...W].includes(reply)) throw Error("illegal reply");
        log("B2",xy(e.x),"W2",xy(reply));
    }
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
            const E = get(P,t,()=>({edges:[]})).edges;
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
        else if (k===1) opening(node);
    }
    log("W"+k+" parents and retained (D4 / translation)",
        P.size,countTranslated(P),bad.size,countTranslated(bad));
    return bad;
}
function main() {
    let R = initial();
    report(R,7);
    for (const m of [6,5]) {
        R = step(R,m);
        report(R,m);
    }
    let B = leaves(R);
    R = null;
    for (let k=4; k>0 && B.size; k--) B = previous(B,k);
    if (B.size) throw Error("Inconclusive at the root");
    log("PASS: White can prevent Black from winning with nine stones. N >= 19.");
}
main();

