"use strict";
// Corollary on 15x15. Requires verified plane first choices from both dumps.
// This counts the guaranteed family only. It does not classify other pairs.
const fs = require("node:fs");
const read = dir => fs.readFileSync(dir+"/opening.txt","ascii").trim().split(/\r?\n/).sort();
const a=read("cpp-out"),b=read("js-out");
if(a.length!==20 || new Set(a).size!==20 || JSON.stringify(a)!==JSON.stringify(b))throw Error("opening sets differ");
const points=a.map(s=>s.split(",").map(Number));
const m=15;
const inside=([x,y])=>x>=0&&x<m&&y>=0&&y<m;
const board=[];
for(let x=0;x<m;x++)for(let y=0;y<m;y++)board.push([x,y]);
let unrestricted=0, pairs=0;
const orbits=new Set();
function id([x,y]){return x*m+y;}
function image([x,y],d){
    if(d&1)x=m-1-x;
    if(d&2)y=m-1-y;
    return d&4?[y,x]:[x,y];
}
for(const [x,y] of board){
    const first=[x,y];
    const translated=points.map(([dx,dy])=>[x+dx,y+dy]);
    const outside=translated.some(p=>!inside(p));
    if(outside)unrestricted++;
    if(outside!==(Math.min(x,y,m-1-x,m-1-y)<=1))throw Error("rim mismatch");
    const white=outside?board.filter(w=>id(w)!==id(first)):translated;
    for(const w of white){
        if(!inside(w)||id(first)===id(w))throw Error("illegal");
        let key=Infinity;
        for(let d=0;d<8;d++)key=Math.min(key,id(image(first,d))*m*m+id(image(w,d)));
        orbits.add(key);
        pairs++;
    }
}
console.log("Black openings with arbitrary first White choice in this construction:",unrestricted);
console.log("Guaranteed ordered opening pairs:",pairs,"out of",m*m*(m*m-1));
console.log("D4 orbits of the guaranteed pairs:",orbits.size);
if(unrestricted!==104 || pairs!==25716)throw Error("unexpected count");
