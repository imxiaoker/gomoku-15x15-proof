// Infinite-plane five-in-a-row. C++17, no external dependencies.
// A row (A,H) means that A black implies a white stone in H.
// Translation only. Points are pairs, with checked arithmetic. No packed coordinates.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <filesystem>
#include <iterator>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>
#include <type_traits>

using namespace std;
bool dump=false;
using P = pair<int,int>;
using S = vector<P>;
using Rows = vector<S>;
const P O{0,0};
void require(bool b, const char *msg){if(!b)throw runtime_error(msg);}
P shift(P p, P q, int sign=1){
    long long x=p.first+sign*(long long)q.first, y=p.second+sign*(long long)q.second;
    require(-1000000<x && x<1000000 && -1000000<y && y<1000000,"coordinate guard");
    return {(int)x,(int)y};
}
S translated(S a,P q,int sign=1){ for(auto &p:a)p=shift(p,q,sign);return a; }
S normalized(S a){sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());return a;}
S unite(const S&a,const S&b){S z;set_union(a.begin(),a.end(),b.begin(),b.end(),back_inserter(z));return z;}
S minusset(const S&a,const S&b){S z;set_difference(a.begin(),a.end(),b.begin(),b.end(),back_inserter(z));return z;}
S intersect(const S&a,const S&b){S z;set_intersection(a.begin(),a.end(),b.begin(),b.end(),back_inserter(z));return z;}
bool sub(const S&a,const S&b){return a.size()<=b.size() && includes(b.begin(),b.end(),a.begin(),a.end());}
bool has(const S&a,P x){return binary_search(a.begin(),a.end(),x);}
struct Hash{
    size_t operator()(const S&a)const{
        uint64_t h=0xcbf29ce484222325ULL;
        for(P p:a){h=(h^(uint32_t)p.first)*0x100000001b3ULL; h=(h^(uint32_t)p.second)*0x100000001b3ULL;}
        return (size_t)(h^(h>>37));
    }
};
using Table=unordered_map<S,Rows,Hash>;
using Keys=unordered_set<S,Hash>;
// Enumerate subsets of a small BLACK support, never a power set of all replies.
template<class Func> void eachpart(const S&a,Func visit){
    require(a.size()<=9,"black support too large");
    S b;b.reserve(a.size());
    for(unsigned mask=0;mask<(1u<<a.size());mask++){
        b.clear(); for(size_t i=0;i<a.size();i++)if((mask>>i)&1)b.push_back(a[i]);
        visit(b);
    }
}
// Keep only minimal white conditions at one fixed support.
void put(Rows&f,const S&h){
    for(auto&g:f)if(sub(g,h))return;
    f.erase(remove_if(f.begin(),f.end(),[&](const S&g){return sub(h,g);}),f.end());
    f.push_back(h);
}
void add(Table&t,const S&a,const S&h){
    require(!a.empty() && is_sorted(a.begin(),a.end()) && is_sorted(h.begin(),h.end()) && intersect(a,h).empty(),"malformed row");
    P o=a.front();
    put(t[translated(a,o,-1)],translated(h,o,-1));
}
// Compare each support with strict subsets, in increasing order of size.
void prune(Table&t,int m){
    for(int n=2;n<=m;n++){
        for(auto it=t.begin();it!=t.end();){
            const S&a=it->first;Rows&f=it->second;
            if((int)a.size()!=n){++it;continue;}
            eachpart(a,[&](const S&b){
                if(b.empty()||b.size()==a.size()||f.empty())return;
                auto k=t.find(translated(b,b.front(),-1));
                if(k==t.end())return;
                for(auto&g:k->second){
                    S d=minusset(translated(g,b.front()),a);
                    f.erase(remove_if(f.begin(),f.end(),[&](const S&h){return sub(d,h);}),f.end());
                }
            });
            if(f.empty())it=t.erase(it);else ++it;
        }
    }
}
// Windows through the origin. Generate fours, then pairs of threes at a common gap.
Table terminal(){
    vector<S> windows;
    for(P d:S{{1,0},{0,1},{1,-1},{1,1}})for(int start=-4;start<=0;start++){
        S w;for(int i=start;i<start+5;i++)w.emplace_back(i*d.first,i*d.second);
        windows.push_back(normalized(w));
    }
    Table t;
    for(auto&w:windows)add(t,minusset(w,{O}),{O});
    for(auto&l:windows)for(auto&r:windows)for(P b:l)for(P c:r){
        if(b==O||c==O||b==c||has(l,c)||has(r,b))continue;
        S h=normalized({O,b,c});
        add(t,minusset(unite(l,r),h),h);
    }
    prune(t,7);return t;
}

// Anchor the new black move at 0. Build every union of size <=m.
// Index the nonempty part that an added support contributes by its overlap.
// With a largest support first, the next support is never larger than the
// current union. An overlap may be empty because 0 has already been removed.
vector<Keys> unions(const Table&d,int m){
    vector<Keys> l(m+1);
    unordered_map<S,Keys,Hash> ix;
    for(auto&line:d){
        const S&b=line.first;int k=(int)b.size();
        require(k>=1&&k<=m,"trigger size");
        l[k].insert(b);
        if(k==m)continue;
        eachpart(b,[&](const S&a){
            int r=k-(int)a.size();
            if(r>0&&r+k<=m)ix[a].insert(minusset(b,a));
        });
    }
    for(int k=1;k<m;k++)for(auto&u:l[k])eachpart(u,[&](const S&a){
        auto it=ix.find(a);if(it==ix.end())return;
        for(auto&z:it->second){
            if(z.size()+a.size()>u.size() || z.size()+u.size()>(size_t)m)continue;
            S v=unite(u,z);
            if(v.size()==u.size()+z.size())l[v.size()].insert(move(v));
        }
    });
    return l;
}

// Mark one unresolved common point as black, or include a set excluding it.
// A marked point must belong to every subsequent set. When there is no
// undecided common point, fixed is the exact intersection. Larger unions
// with the same intersection cannot strengthen the implication.
struct Derive{
    const S&u;
    const Rows&f;
    int room;
    Table seen;
    void visit(const S&pending,const S&fixed,const S&all){
        if(pending.empty()){ put(seen[fixed],all);return; }
        auto done=seen.find(fixed);
        if(done!=seen.end())for(auto&b:done->second)if(sub(b,all))return;
        P p=pending.back();
        if((int)fixed.size()<room)
            visit(S(pending.begin(),pending.end()-1),unite(fixed,{p}),all);
        for(auto&h:f)if(!has(h,p)&&sub(fixed,h)){
            visit(intersect(pending,h),fixed,unite(all,h));
        }
    }
    void run(Table&out){
        S common=f.front();
        for(auto&h:f)common=intersect(common,h);
        if((int)common.size()>room)return;
        for(auto&h:f)visit(h,{},h);
        for(auto&kv:seen){
            S a=unite(u,kv.first);
            for(auto&v:kv.second)add(out,a,unite(minusset(v,kv.first),{O}));
        }
    }
};

Table step(const Table&t,int m){
    Table out,d;
    for(auto&[a,f]:t){
        if(a.size()<=(size_t)m)out.emplace(a,f);
        for(P p:a){
            S b=translated(minusset(a,{p}),p,-1);
            require(!b.empty()&&!d.count(b),"root collision");
            Rows&z=d[b];for(auto&h:f)z.push_back(translated(h,p,-1));
        }
    }
    auto l=unions(d,m);
    cout<<"W"<<m<<" unions by size (translations only, anchor fixed)";
    for(auto&v:l)cout<<" "<<v.size();
    cout<<endl;
    for(int k=1;k<=m;k++)for(auto&u:l[k]){
        Rows f;
        eachpart(u,[&](const S&b){
            auto it=d.find(b);if(it==d.end())return;
            for(auto&h:it->second)put(f,minusset(h,u));
        });
        require(!f.empty(),"missing trigger");
        sort(f.begin(),f.end(),[](const S&a,const S&b){return a.size()<b.size();});
        Derive engine{u,f,m-k,{}};
        engine.run(out);
    }
    prune(out,m);
    return out;
}

void encode(ostream&os,const S&a){
    const char*sep="";
    for(auto&[x,y]:a){os<<sep<<x<<','<<y;sep=";";}
}
template<class T> void exportLayer(const T&t,string label){
    if(!dump)return;
    ofstream file("cpp-out/"+label+".txt",ios::binary);
    for(auto&kv:t){
        if constexpr(is_same_v<T,Table>){
            for(auto&h:kv.second){encode(file,kv.first);file<<'|';encode(file,h);file<<'\n';}
        }else{encode(file,kv.first);file<<'\n';}
    }
    file.close();require(bool(file),"output failed");
}
void show(const Table&t,int k){
    exportLayer(t,"R"+to_string(k));
    size_t ct=0,maxrows=0,maxh=0;
    map<int,pair<int,int>> bysize;
    for(auto&[a,f]:t){
        require(!a.empty()&&a.front()==O&&(int)a.size()<=k,"shape in report");
        ct+=f.size();auto&v=bysize[(int)a.size()];v.first++;v.second+=(int)f.size();
        maxrows=max(maxrows,f.size());
        for(auto&h:f)maxh=max(maxh,h.size());
    }
    cout<<"R"<<k<<" supports="<<t.size()<<" rows="<<ct<<" max_per_support="<<maxrows<<" max_white_size="<<maxh<<" by_size";
    for(auto&[n,b]:bysize)cout<<" "<<n<<"["<<b.first<<","<<b.second<<"]";
    cout<<endl;
}

// For W5 to W1 compute BEFORE-White obstruction predicates on small supports.
// Each entry is a test: the indicated support is black, and predicate(W)
// is true. It depends only on white points from a finite scope. There is
// no bound on how far an actual black stone may be placed.
struct Node;
struct Link {
    P gap;                    // black point removed from the child support
    P shiftBy;                // child's local coordinates + shiftBy = our frame
    const Node* child;
};
struct Node {
    mutable map<S,bool> memo;
    S black;
    S scope;
    Rows leaf;
    vector<Link> next;
};
using Layer=unordered_map<S,Node,Hash>;
using Index=unordered_map<S,vector<Link>,Hash>;
void append(S&v,const S&s){v.insert(v.end(),s.begin(),s.end());}
void setup(Node&n){
    S z;
    for(auto&h:n.leaf)append(z,h);
    for(auto&e:n.next){
        z.push_back(e.gap);append(z,translated(e.child->scope,e.shiftBy));
    }
    n.scope=minusset(normalized(move(z)),n.black);
}
bool bad(const Node&,const S&);
// Return one failed test. Its dependence set contains every possible repair.
// Return no test if passing already works.
const Link* failed(const Node&n,const S&w){
    for(auto&e:n.next){
        if(has(w,e.gap))continue;
        S childW=translated(w,e.shiftBy,-1);
        if(bad(*e.child,childW))return &e;
    }
    return nullptr;
}
bool nonleaf(const Node&n,const S&w);
bool bad(const Node&n,const S&w){
    if(!n.leaf.empty()){
        bool first=true; S common;
        for(auto&h:n.leaf){
            bool hit=false;
            for(P p:w)if(has(h,p)){hit=true;break;}
            if(hit)continue;
            if(first){common=h;first=false;}
            else common.erase(remove_if(common.begin(),common.end(),[&](P p){return !has(h,p);}), common.end());
            if(common.empty())return true;
        }
        return false;
    }
    S key;
    for(P p:w)if(has(n.scope,p))key.push_back(p);
    auto it=n.memo.find(key);
    if(it!=n.memo.end())return it->second;
    bool result=nonleaf(n,key);
    if(n.memo.size()<4000)n.memo.emplace(move(key),result);
    return result;
}
bool nonleaf(const Node&n,const S&w){
    const Link*e=failed(n,w);
    if(!e)return false;
    // Trying the deleted point first is only an ordering choice.
    S choices{e->gap};append(choices,translated(e->child->scope,e->shiftBy));
    for(P y:choices){
        if(has(n.black,y)||has(w,y))continue;
        if(!failed(n,unite(w,{y})))return false;
    }
    return true;
}
// Parent support B=T minus p normalized at its first point.
// If p is already black, no intervention at p is legal. This branch
// models a child support already contained in the parent (an arbitrary
// fresh black move elsewhere still leaves T black).
Index parentIndex(const Layer&kids){
    Index ix;
    for(auto&[a,child]:kids)for(P p:a){
        S b=minusset(a,{p});require(!b.empty(),"empty parent");
        P anchor=b.front();
        ix[translated(b,anchor,-1)].push_back({shift(p,anchor,-1),shift(O,anchor,-1),&child});
    }
    return ix;
}
// Frame at an arbitrary union of activated supports. All subsets are tested.
Node makeNode(const S&a,const Table* clauses,const Index*ix){
    Node n;n.black=a;
    eachpart(a,[&](const S&b){
        if(b.empty())return;
        P t=b.front();S key=translated(b,t,-1);
        if(clauses){
            auto k=clauses->find(key);
            if(k!=clauses->end())for(auto&h:k->second)put(n.leaf,minusset(translated(h,t),a));
        }else{
            auto k=ix->find(key);
            if(k!=ix->end())for(auto e:k->second){
                n.next.push_back({shift(e.gap,t),shift(e.shiftBy,t),e.child});
            }
        }
    });
    require(!n.next.empty()||!n.leaf.empty(),"missing activated test");
    sort(n.next.begin(),n.next.end(),[](const Link&a,const Link&b){return a.child->scope.size()<b.child->scope.size();});
    setup(n);
    return n;
}
S canon(const S&a){return translated(a,a.front(),-1);}
// At most j black stones. Any two active supports intersect if twice
// the minimum support size exceeds j. Starting at a largest support,
// glue all translations overlapping at a point, in increasing union size.
template<class T> vector<Keys> glued(const T&tests,int j){
    vector<Keys> levels(j+1);
    for(auto&row:tests){
        const S&b=row.first;
        require(b.size()<=(size_t)j && 2*b.size()>(size_t)j,"overlap hypothesis failed");
        levels[b.size()].insert(b);
    }
    // Index any nonempty overlap in a support, keyed up to translation.
    unordered_map<S,Keys,Hash> ext;
    for(auto&row:tests){
        auto&b=row.first;if((int)b.size()==j)continue;
        eachpart(b,[&](const S&u){
            if(u.empty()||u.size()==b.size()||2*b.size()-u.size()>(size_t)j)return;
            ext[canon(u)].insert(translated(minusset(b,u),u.front(),-1));
        });
    }
    for(int k=1;k<j;k++)for(auto&a:levels[k])eachpart(a,[&](const S&u){
        if(u.empty()||u.size()==a.size())return;
        auto it=ext.find(canon(u));if(it==ext.end())return;
        for(auto&r:it->second){
            if(u.size()+r.size()>a.size()||a.size()+r.size()>(size_t)j)continue;
            S v=unite(a,translated(r,u.front()));
            if(v.size()==a.size()+r.size())levels[v.size()].insert(canon(v));
        }
    });
    return levels;
}
// Complete the union only with black blockers inside the finite dependence
// set. All other black points neither activate a test nor obstruct a reply.
void extend(Keys&out,const S&u,const S&points,size_t from,S&extra,size_t room){
    out.insert(canon(unite(u,extra)));
    if(room==0)return;
    for(size_t i=from;i<points.size();i++){
        extra.push_back(points[i]);extend(out,u,points,i+1,extra,room-1);extra.pop_back();
    }
}
Layer before(int j,const Table*clauses,const Layer*kids){
    Index ix;
    if(kids)ix=parentIndex(*kids);
    auto levels=clauses?glued(*clauses,j):glued(ix,j);
    Keys candidates;
    for(auto&level:levels)for(auto&u:level){
        if((int)u.size()==j)candidates.insert(u);
        else {
            Node n=makeNode(u,clauses,&ix);S extra;
            extend(candidates,u,n.scope,0,extra,j-u.size());
        }
    }
    Layer layer;
    map<size_t,size_t> cnt,tot;
    for(auto&a:candidates){
        ++tot[a.size()];
        Node n=makeNode(a,clauses,&ix);
        if(bad(n,{})){
            ++cnt[a.size()];layer.emplace(a,move(n));
        }
    }
    cout<<"W"<<j<<" unions";
    for(auto&u:levels)cout<<" "<<u.size();
    cout<<"  tested="<<candidates.size()<<" retained="<<layer.size()<<"  by_support_size";
    for(auto&[l,t]:tot)cout<<" "<<l<<"["<<t<<","<<cnt[l]<<"]";
    cout<<endl;
    exportLayer(layer,"W"+to_string(j));
    return layer;
}
// A sufficient policy. The following response table was obtained from the
// JavaScript search. Each entry is verified below, not assumed to be good.
void opening(const Layer&two){
    const map<P,map<P,P>> table={
        {{1,-1}, {
            {{-1,-1},{-2,-2}},
            {{1,1},{2,2}},
            {{-1,1},{0,1}},
            {{-1,0},{-2,0}},
            {{1,0},{2,0}},
            {{0,-1},{0,-2}},
            {{0,1},{0,2}}
        }},
        {{1,0}, {
            {{1,-1},{0,-1}},
            {{-1,-1},{-2,-2}},
            {{1,1},{0,1}},
            {{-1,1},{-2,2}},
            {{-1,0},{-2,0}},
            {{0,-1},{0,-2}},
            {{0,1},{0,2}}
        }},
        {{2,1}, {
            {{1,-1},{2,-2}},
            {{-1,-1},{0,-1}},
            {{1,1},{-1,-1}},
            {{-1,1},{-1,0}},
            {{-1,0},{-2,0}},
            {{1,0},{1,-1}},
            {{0,-1},{-1,-1}},
            {{0,1},{0,2}}
        }},
        {{2,2}, {
            {{1,-1},{0,-1}},
            {{-1,-1},{0,-1}},
            {{1,1},{0,1}},
            {{-1,1},{0,1}},
            {{-1,0},{-2,0}},
            {{1,0},{0,-1}},
            {{0,-1},{0,-2}},
            {{0,1},{-1,0}}
        }}
    };
    Index ix=parentIndex(two);
    require(ix.size()==1&&ix.count({O}),"unexpected first support");
    Node n=makeNode({O},nullptr,&ix);
    set<P> seen;
    for(auto&e:n.next){
        P p=e.gap;
        require(p!=O && abs(p.first)<=1 && abs(p.second)<=1 &&
                seen.insert(p).second,"invalid exceptional move");
        require(bad(*e.child,{}),"pass control failed");
    }
    require(seen.size()==8,"unexpected number of neighbors");
    set<P> choices;
    int covered=0;
    for(auto&[first,replies]:table){
        require(first!=O,"illegal first defense");
        int used=0;
        for(auto&e:n.next){
            P p=e.gap;
            if(p==first)continue;
            P y=replies.at(p);
            require(p!=y&&y!=first&&y!=O,"illegal second defense");
            S whites=translated(normalized({first,y}),e.shiftBy,-1);
            require(failed(*e.child,whites)==nullptr,"unverified second defense");
            ++used;
        }
        require((size_t)used==replies.size(),"unused opening entry");
        cout<<"W1 ("<<first.first<<","<<first.second<<"): "<<used<<" exceptional B2 replies checked"<<endl;
        covered+=used;
        for(int sx:{-1,1})for(int sy:{-1,1}){
            choices.emplace(sx*first.first,sy*first.second);
            choices.emplace(sx*first.second,sy*first.first);
        }
    }
    require(choices.size()==20&&covered==30,"unexpected opening count");
    if(dump){
        ofstream file("cpp-out/opening.txt",ios::binary);
        for(auto p:choices){encode(file,{p});file<<'\n';}
        file.close();require(bool(file),"opening dump failed");
    }
    cout<<"W1: 20 sufficient choices under symmetry; 8 adjacent B2 defeat pass in this test"<<endl;
}
int main(int argc,char**argv){
    if(argc==2&&string(argv[1])=="--dump")dump=true;
    else if(argc!=1){cerr<<"Usage: plane19 [--dump]"<<endl;return 2;}
    if(dump)require(filesystem::create_directory("cpp-out"),"cpp-out must be a new directory");
    Table t=terminal();show(t,7);
    for(int k=6;k>=5;--k){t=step(t,k);show(t,k);}
    Layer layers[6];
    layers[5]=before(5,&t,nullptr);
    t.clear();
    for(int j=4;j>=2;--j)layers[j]=before(j,nullptr,&layers[j+1]);
    opening(layers[2]);
    cout<<"PASS: checked defense through the ninth black move"<<endl;
    return 0;
}
