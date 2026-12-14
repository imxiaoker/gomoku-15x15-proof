"use strict";
// After both programs have run with --dump in the same fresh directory.
// Compare complete lists in memory, regardless of their enumeration order.
// A digest is reported for reproducibility only. The check is exact.
const fs=require("node:fs"),crypto=require("node:crypto");
function lines(path){
    const text=fs.readFileSync(path,"ascii").replace(/\r/g,"");
    if(!text.endsWith("\n")) throw Error("not newline-terminated: "+path);
    const a=text.slice(0,-1).split("\n").sort();
    for(let i=0;i<a.length;i++){
        if(a[i]==="" || a[i]===a[i-1])throw Error("empty or duplicate row: "+path);
    }
    return a;
}
const counts={R7:2460,R6:60156,R5:815736,W5:42295,W4:5472,W3:214,W2:4};
let n=0;
for(const [key,count] of Object.entries(counts)){
    const path=key+".txt", a=lines("cpp-out/"+path), b=lines("js-out/"+path);
    if(a.length!==b.length) throw Error(key+" length mismatch "+a.length+" / "+b.length);
    for(let i=0;i<a.length;i++)if(a[i]!==b[i]) throw Error(key+" "+i+" "+a[i]+" / "+b[i]);
    if(a.length!==count)throw Error(key+" changed count "+a.length);
    const digest=crypto.createHash("sha256").update(a.join("\n")+"\n","ascii").digest("hex");
    console.log(key,"rows",a.length,"sha256",digest);
    n+=a.length;
}
console.log("MATCH: "+n+" rows, exact comparison");
const first=lines("cpp-out/opening.txt"), second=lines("js-out/opening.txt");
if(first.length!==20 || second.length!==20 || !first.every((v,i)=>v===second[i]))
    throw Error("opening discrepancy");
console.log("MATCH: 20 sufficient first defenses checked separately");
