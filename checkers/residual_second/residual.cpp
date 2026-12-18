// C++17. Input is a stream of graph6 records, one per line.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <string>
#include <vector>
using namespace std;
using Mask = unsigned;
int pop(Mask x) { return __builtin_popcount(x); }
int bit(Mask x) { return __builtin_ctz(x); }
int n, threshold, slack, low, high, maxScore=200;
long long inputs, nodes, hits, discarded;
struct Graph {
    array<Mask,15> a{};
    int edges() const {
        int s=0; for(int i=0;i<n;++i) s+=pop(a[i]); return s/2;
    }
    void toggle(int i,int j) { a[i]^=1u<<j; a[j]^=1u<<i; }
};
struct Tri { int i,j,h; Mask mask() const { return (1u<<i)|(1u<<j)|(1u<<h); } };
void flip(Graph &g,Tri t) { g.toggle(t.i,t.j); g.toggle(t.i,t.h); g.toggle(t.j,t.h); }
bool fits(const Graph &g,Tri t) {
    return !(g.a[t.i]&((1u<<t.j)|(1u<<t.h))) && !(g.a[t.j]&(1u<<t.h));
}
Graph read6(const string &s) {
    n=s.at(0)-63;
    if(n<1||n>15||s.size()!=1+(n*(n-1)/2+5)/6) abort();
    Graph g; int p=0;
    for(int j=1;j<n;++j) for(int i=0;i<j;++i,++p)
        if((s[1+p/6]-63)&(32>>(p%6))) g.toggle(i,j);
    return g;
}
string write6(const Graph &g) {
    string s(1+(n*(n-1)/2+5)/6,63); s[0]+=n; int p=0;
    for(int j=1;j<n;++j) for(int i=0;i<j;++i,++p)
        if(g.a[i]&(1u<<j)) s[1+p/6]+=32>>(p%6);
    return s;
}
// A packing containing edge ij uses exactly one of its common neighbours.
// Otherwise the edge can be discarded. Branch first on a least positive codegree.
bool packs(Graph &g,int need) {
    if(need<=0) return true;
    int x=-1,y=-1,best=99,live=0; Mask common=0,parity=0;
    for(int i=0;i<n;++i) for(Mask a=(g.a[i]>>(i+1))<<(i+1);a;a&=a-1) {
        int j=bit(a); Mask c=g.a[i]&g.a[j]; if(!c) continue;
        if(need==1) return true;
        ++live;parity^=(1u<<i)|(1u<<j);
        if(pop(c)<best) { best=pop(c);x=i;y=j;common=c; }
    }
    int unused=live-3*need;
    if(unused<pop(parity)/2 || (!parity && (unused==1 || unused==2))) return false;
    g.toggle(x,y);
    bool yes=false;
    for(Mask c=common;c&&!yes;c&=c-1) {
        int j=bit(c); g.toggle(x,j);g.toggle(y,j);
        yes=packs(g,need-1); g.toggle(x,j);g.toggle(y,j);
    }
    if(!yes) yes=packs(g,need);
    g.toggle(x,y); return yes;
}
struct Cut { int cost; Mask side; };
Cut mincut(const Graph &g) {
    int cost=g.edges(); Cut best{cost,0}; Mask side=0;
    for(unsigned i=1;i<(1u<<(n-1));++i) {
        int v=bit(i);
        int delta=2*pop(g.a[v]&side)-pop(g.a[v]);
        cost+=((side>>v)&1)?-delta:delta;
        side^=1u<<v;
        if(cost<best.cost) best={cost,side};
        if(!cost) break;
    }
    return best;
}
void hit(const Graph &g,int r) {
    ++hits; cout<<write6(g)<<" "<<r<<" "<<g.edges()-r<<"\n";
    if(!slack && 2*(g.edges()-r)>n*(n-1)/2) {
        cout.flush(); cerr<<"WEAK_HIT "<<write6(g)<<" r="<<r<<"\n";
    }
}
using EdgeSet=__uint128_t;
EdgeSet edgebit(int i,int j) { return EdgeSet(1)<<(j*(j-1)/2+i); }
EdgeSet triEdges(Tri t) { return edgebit(t.i,t.j)|edgebit(t.i,t.h)|edgebit(t.j,t.h); }
int countEdges(EdgeSet u) { return __builtin_popcountll(uint64_t(u))+__builtin_popcountll(uint64_t(u>>64)); }
struct Set {
    array<uint64_t,8> bits{};
    void insert(int x) { bits[x/64]|=uint64_t(1)<<(x%64); }
};
int words=0, nt=0;
array<Tri,455> triangles;
int triID[15][15][15];
array<EdgeSet,455> triSupport;
array<Set,455> conflicts;
vector<Set> monochrome;
EdgeSet starEdges[15]{};
void initSets() {
    for(int i=0;i<n;++i) for(int j=i+1;j<n;++j){starEdges[i]|=edgebit(i,j);starEdges[j]|=edgebit(i,j);}
    nt=0; conflicts={};
    for(int i=0;i<n;++i) for(int j=i+1;j<n;++j) for(int h=j+1;h<n;++h) {
        triID[i][j][h]=triID[i][h][j]=triID[j][i][h]=triID[j][h][i]=triID[h][i][j]=triID[h][j][i]=nt;
        triangles[nt]={i,j,h}; triSupport[nt]=triEdges(triangles[nt]); ++nt;
    }
    words=(nt+63)/64; monochrome.assign(1u<<(n-1),{});
    for(int i=0;i<nt;++i) {
        for(int j=0;j<nt;++j) if(triSupport[i]&triSupport[j]) conflicts[i].insert(j);
        Mask t=triangles[i].mask(),outside=((1u<<(n-1))-1)&~t;
        for(Mask a=outside;;a=(a-1)&outside) {
            monochrome[a].insert(i);
            if(!(t&(1u<<(n-1)))) monochrome[a|t].insert(i);
            if(!a) break;
        }
    }
}
bool packSet(Set cand,int count,int want) {
    if(want<2) return !want||count>0;
    for(int j=0;j<words;++j) for(uint64_t u=cand.bits[j];u;u&=u-1) {
        if(count--<want) return false;
        int idx=64*j+__builtin_ctzll(u);
        cand.bits[j]&=~(uint64_t(1)<<(idx%64));
        Set next; int left=0;
        for(int w=j;w<words;++w) {
            next.bits[w]=cand.bits[w]&~conflicts[idx].bits[w];
            left+=__builtin_popcountll(next.bits[w]);
        }
        if(left>=want-1 && packSet(next,left,want-1)) return true;
    }
    return false;
}
bool growPacking(const Graph &g,int idx,int p,Set &active) {
    Tri t=triangles[idx]; int v[]={t.i,t.j,t.h};
    Mask other[3]; int types=0;
    active.insert(idx);
    for(int i=0;i<3;++i) {
        int a=v[i],b=v[(i+1)%3]; other[i]=(g.a[a]&g.a[b])&~t.mask();
        types+=!!other[i];
        for(Mask u=other[i];u;u&=u-1) active.insert(triID[a][b][bit(u)]);
    }
    if(types<2) return true;
    for(int i=0;i<3;++i) for(int j=i+1;j<3;++j) {
        for(Mask u=other[i];u;u&=u-1) for(Mask w=other[j]&~(1u<<bit(u));w;w&=w-1) {
            int a=triID[v[i]][v[(i+1)%3]][bit(u)], b=triID[v[j]][v[(j+1)%3]][bit(w)];
            Set rest; int count=0;
            for(int h=0;h<words;++h) {
                rest.bits[h]=active.bits[h]&~(conflicts[a].bits[h]|conflicts[b].bits[h]);
                count+=__builtin_popcountll(rest.bits[h]);
            }
            if(count>=p && packSet(rest,count,p)) return false;
        }
    }
    return true;
}
int robustBonus(const Graph &g,const Set &av) {
    // Merging two independently flipped blocks fixes their relative colours.
    // Unknown internal edges can hurt the surplus only if monochromatic.
    Graph upper=g;
    for(int j=0;j<words;++j) for(uint64_t u=av.bits[j];u;u&=u-1) {
        Tri t=triangles[64*j+__builtin_ctzll(u)];
        upper.a[t.i]|=(1u<<t.j)|(1u<<t.h);
        upper.a[t.j]|=(1u<<t.i)|(1u<<t.h);
        upper.a[t.h]|=(1u<<t.i)|(1u<<t.j);
    }
    int same[15][15]{},opposite[15][15]{};
    for(int i=1;i<n;++i) for(int j=0;j<i;++j) {
        same[i][j]=same[j][i]=-int((upper.a[i]>>j)&1);
        opposite[i][j]=opposite[j][i]=(g.a[i]>>j)&1;
    }
    Mask alive=(1u<<n)-1;
    int score=0;
    for(;;) {
        int best=0,bi=-1,bj=-1; bool invert=false;
        for(Mask i=alive;i;i&=i-1) for(Mask j=i&(i-1);j;j&=j-1) {
            int a=bit(i),b=bit(j);
            if(same[a][b]>best) { best=same[a][b];bi=a;bj=b;invert=false; }
            if(opposite[a][b]>best) { best=opposite[a][b];bi=a;bj=b;invert=true; }
        }
        if(!best) return score;
        score+=best; alive&=~(1u<<bj);
        for(Mask c=alive&~(1u<<bi);c;c&=c-1) {
            int v=bit(c);
            same[bi][v]=same[v][bi]=same[bi][v]+(invert?opposite[bj][v]:same[bj][v]);
            opposite[bi][v]=opposite[v][bi]=opposite[bi][v]+(invert?same[bj][v]:opposite[bj][v]);
        }
    }
}
Graph base;
array<int,15> baseDegree;
int triDegree(int id) {auto t=triangles[id];return baseDegree[t.i]+baseDegree[t.j]+baseDegree[t.h];}
array<Set,455> checkedPair, badPair;
array<unsigned long long,455> stamp{};
unsigned long long serial=0;
bool incompatiblePair(int x,int y) {
    if(stamp[x]!=serial) { checkedPair[x]={};badPair[x]={};stamp[x]=serial; }
    uint64_t bitY=uint64_t(1)<<(y%64);
    if(checkedPair[x].bits[y/64]&bitY) return badPair[x].bits[y/64]&bitY;
    if(stamp[y]!=serial) { checkedPair[y]={};badPair[y]={};stamp[y]=serial; }
    checkedPair[x].insert(y); checkedPair[y].insert(x);
    Tri tx=triangles[x],ty=triangles[y];
    Graph g=base; flip(g,tx); flip(g,ty);
    Mask mx=tx.mask(), my=ty.mask();
    int original=triDegree(x)+triDegree(y)+12+2*pop(mx&my);
    int ids[96],costs[96],len=0;
    for(int id:{x,y}) {
        Tri t=triangles[id]; int v[]={t.i,t.j,t.h};
        for(int i=0;i<3;++i) {
            int a=v[i],b=v[(i+1)%3];
            for(Mask u=(g.a[a]&g.a[b])&~t.mask();u;u&=u-1) {
                int h=bit(u), z=triID[a][b][h];
                Mask m=triangles[z].mask();
                int cost=triDegree(z)+2*(pop(m&mx)+pop(m&my));
                for(int l=0;l<len;++l) if(!(triSupport[z]&triSupport[ids[l]])) {
                    if(cost+costs[l]-2*pop(m&triangles[ids[l]].mask())<original) {
                        badPair[x].insert(y); badPair[y].insert(x);return true;
                    }
                }
                ids[len]=z;costs[len]=cost;++len;
            }
        }
    }
    return false;
}
// A clique of mutually incompatible triples contributes at most one member.
bool tooFewGroups(Set pool,int need) {
    for(int group=1;group<need;++group) {
        Set candidates=pool;
        for(int w=0;w<words;++w) while(candidates.bits[w]) {
            int idx=64*w+__builtin_ctzll(candidates.bits[w]);
            pool.bits[w]&=~(uint64_t(1)<<(idx%64));
            for(int j=w;j<words;++j) {
                uint64_t bad=conflicts[idx].bits[j];
                if(stamp[idx]==serial) bad|=badPair[idx].bits[j];
                candidates.bits[j]&=bad&pool.bits[j];
            }
        }
        bool left=false;for(int j=0;j<words;++j) left|=bool(pool.bits[j]);
        if(!left) return true;
    }
    return false;
}
// Accumulate cut inequalities. The hypothetical response for selecting the
// next cut may reuse edges; the rejection inequality relaxes disjointness.
bool cutGame(const Graph &g,int p,int from,int to,const Set &av,Mask side) {
    int ids[455],w[455]{},len=0,baseCost=0;
    for(int j=0;j<words;++j) for(uint64_t u=av.bits[j];u;u&=u-1)
        ids[len++]=64*j+__builtin_ctzll(u);
    for(int round=1;round<=5;++round) {
        if(side>>(n-1)) side^=(1u<<n)-1;
        int x=0;
        for(Mask u=side;u;u&=u-1) x+=pop(g.a[bit(u)]&~side);
        baseCost+=g.edges()-x-2*p;
        const Set &mono=monochrome[side];int hist[11]{};
        for(int i=0;i<len;++i) {
            int id=ids[i]; w[i]+=int((mono.bits[id/64]>>(id%64))&1);
            ++hist[w[i]];
        }
        int selected=0,total=baseCost,cutoff=round,left=0;
        for(int val=round;val>=0;--val) {
            int maxCount=(2*val>=round?to:from)-p;
            int take=min(hist[val],max(0,maxCount-selected));
            if(take) {total+=take*(2*val-round);selected+=take;cutoff=val;left=take;}
        }
        if(round>=2 && total>=round*(1-slack)) {
            EdgeSet support[6]{};
            for(int i=0;i<len;++i) support[w[i]]|=triSupport[ids[i]];
            int caps[6]{},nitems=0;EdgeSet all=0;
            for(int val=round;val>0;--val) {
                all|=support[val];nitems+=hist[val];caps[val]=min(nitems,countEdges(all)/3);
            }
            int ub=-1000000;
            for(int q=from-p;q<=min(to-p,len);++q) {
                int bound=baseCost-round*q;
                for(int val=1;val<=round;++val) bound+=2*min(q,caps[val]);
                ub=max(ub,bound);
            }
            total=min(total,ub);
        }
        if(total<round*(1-slack)) return true;
        if(round==5) break;
        int edge[15][15]{};
        for(int i=0;i<n;++i) for(Mask a=g.a[i];a;a&=a-1) edge[i][bit(a)]=1;
        for(int i=0;i<len;++i) if(w[i]>cutoff||(w[i]==cutoff&&left-->0)) {
            Tri t=triangles[ids[i]];int v[]={t.i,t.j,t.h};
            for(int j=0;j<3;++j) {int a=v[j],b=v[(j+1)%3];++edge[a][b];++edge[b][a];}
        }
        for(int pass=0;pass<3;++pass) {
            bool improved=false;
            for(int h=0;h<n;++h) {
                int i=(round+h)%n, gain=0;
                for(int j=0;j<n;++j) gain+=(((side>>i)^(side>>j))&1)?-edge[i][j]:edge[i][j];
                if(gain>0) { side^=1u<<i; improved=true; }
            }
            if(!improved) break;
        }
    }
    return false;
}
int nextEquivalent[36][455];
bool branchOrbits(const Graph& g,Mask cut,Set& choices,const Set& avail,int p) {
    auto interchangeableInGraph=[&](int i,int j) {
        return g.a[i]==g.a[j] && g.a[i]==base.a[i] && g.a[j]==base.a[j] &&
               !(((cut>>i)^(cut>>j))&1);
    };
    bool option=false;
    for(int i=1;i<n&&!option;++i) for(int j=0;j<i;++j)
        if(interchangeableInGraph(i,j)) {option=true;break;}
    if(!option) return false;
    EdgeSet link[15]{};
    for(int w=0;w<words;++w) for(uint64_t u=avail.bits[w];u;u&=u-1) {
        auto t=triangles[64*w+__builtin_ctzll(u)];
        link[t.i]|=edgebit(t.j,t.h);
        link[t.j]|=edgebit(t.i,t.h);
        link[t.h]|=edgebit(t.i,t.j);
    }
    auto &next=nextEquivalent[p];
    Mask classes[15]{};
    bool found=false;
    for(int i=0;i<n;++i) {
        classes[i]=1u<<i;
        for(int j=0;j<i;++j) if(interchangeableInGraph(i,j) &&
            !((link[i]^link[j])&~(starEdges[i]|starEdges[j]))) {
            classes[i]=classes[j]|(1u<<i);found=true;break;
        }
        for(Mask a=classes[i];a;a&=a-1)classes[bit(a)]=classes[i];
    }
    if(!found)return false;
    fill(next,next+nt,-1);
    for(int w=words-1;w>=0;--w) {
        uint64_t u=choices.bits[w];
        while(u) {
            int b=63-__builtin_clzll(u),id=64*w+b;u^=uint64_t(1)<<b;
            Tri t=triangles[id];
            int i=bit(classes[t.i]);
            int j=bit(classes[t.j]&~(1u<<i));
            int h=bit(classes[t.h]&~((1u<<i)|(1u<<j)));
            int rep=triID[i][j][h];
            if(rep==id)continue;
            next[id]=next[rep];next[rep]=id;
            choices.bits[w]&=~(uint64_t(1)<<b);
        }
    }
    return true;
}

Mask anchors[2];int nAnchors=0;
Mask descendCut(const int weight[15][15],Mask side) {
    for(int pass=0;pass<4;++pass) {
        bool moved=false;
        for(int i=n-1;i>=0;--i) {
            int gain=0;
            for(int j=0;j<n;++j)gain+=(((side>>i)^(side>>j))&1)?-weight[i][j]:weight[i][j];
            if(gain>0){side^=1u<<i;moved=true;}
        }
        if(!moved)break;
    }
    return side;
}
void makeAnchors(const Graph& f,const Set& cand,int count,int need) {
    nAnchors=0;
    if(need<4 || count<need+3)return;
    Mask side=0,seen=0;
    for(int first=n-1;first>=0;--first)if(!(seen&(1u<<first))) {
        Mask level=1u<<first;seen|=level;bool plus=false;
        while(level){
            if(plus)side|=level;
            Mask adj=0;
            for(Mask a=level;a;a&=a-1)adj|=f.a[bit(a)];
            level=adj&~seen;seen|=level;plus=!plus;
        }
    }
    int w[15][15]{};
    for(int i=0;i<n;++i)for(Mask a=f.a[i];a;a&=a-1)w[i][bit(a)]=max(1,count/need);
    side=descendCut(w,side);anchors[nAnchors++]=side;
    for(int j=0;j<words;++j)for(uint64_t a=cand.bits[j];a;a&=a-1){
        Tri t=triangles[64*j+__builtin_ctzll(a)];int v[]={t.i,t.j,t.h};
        for(int l=0;l<3;++l){int x=v[l],y=v[(l+1)%3];++w[x][y];++w[y][x];}
    }
    Mask alt=descendCut(w,side);
    if(alt!=side)anchors[nAnchors++]=alt;
}

void search(Graph &g,int p,int from,int to,Set avail,int count,const Set &active) {
    ++nodes;
    if(p+count<from) return;
    int k=max(p+1,from),edges=g.edges(),least=count+1;
    Set choices=avail; Mask seed=0;
    bool possibleHit=p>=from, possibleChild=p<to && count>0;
    for(int pivot=-nAnchors;pivot<n;++pivot) {
        Mask side=pivot<0?anchors[pivot+nAnchors]:g.a[pivot];
        int cross=0;
        for(Mask a=side;a;a&=a-1) cross+=pop(g.a[bit(a)]&~side);
        int cost=edges-cross;
        if(cost+slack<=2*p) possibleHit=false;
        if(!possibleChild) {
            if(!possibleHit) return;
            continue;
        }
        int demand=k+p+1-slack-cost;
        if(demand<=0) continue;
        int need=(demand+1)/2,size=0; Set pool;
        if(side>>(n-1)) side^=(1u<<n)-1;
        for(int i=0;i<words;++i) {
            pool.bits[i]=avail.bits[i]&monochrome[side].bits[i];
            size+=__builtin_popcountll(pool.bits[i]);
        }
        int cap=size;
        if(cap>=need && size<=3*need+4) {
            EdgeSet support=0;
            for(int i=0;i<words;++i) for(uint64_t u=pool.bits[i];u;u&=u-1)
                support|=triSupport[64*i+__builtin_ctzll(u)];
            cap=min(cap,countEdges(support)/3);
        }
        to=min(to,2*cap+cost-p-1+slack);
        if(cap<need || 3*p+1-slack-cost>to) possibleChild=false;
        if(!possibleHit && !possibleChild) return;
        if(size-need<least) { least=size-need; choices=pool;seed=side; }
    }
    if(possibleHit && mincut(g).cost+slack>2*p) hit(g,p);
    if(!possibleChild) return;
    if(from-p>=3 && tooFewGroups(avail,from-p)) return;
    if(least>2 && p+3<=from) {
        to=min(to,edges-3*p+2*slack-2-robustBonus(g,avail));
        if(to<from) return;
        if(from-p>=3 && least>=3 && cutGame(g,p,from,to,avail,seed)) return;
    }
    bool twins=from-p>=2 && count>=12 && branchOrbits(g,seed,choices,avail,p);
    for(int j=0;j<words;++j) for(uint64_t u=choices.bits[j];u;u&=u-1) {
        int idx=64*j+__builtin_ctzll(u); Tri t=triangles[idx];
        avail.bits[j]&=~(uint64_t(1)<<(idx%64));
        Set next; int nnext=0;
        for(int i=0;i<words;++i) {
            next.bits[i]=avail.bits[i]&~conflicts[idx].bits[i];
            nnext+=__builtin_popcountll(next.bits[i]);
        }
        if(twins) for(int z=nextEquivalent[p][idx];z>=0;z=nextEquivalent[p][z])
            avail.bits[z/64]&=~(uint64_t(1)<<(z%64));
        if(p+1+nnext<from) continue;
        if(from>=4 && from-p>=3 && nnext>=5) {
            for(int w=0;w<words;++w) for(uint64_t a=next.bits[w];a;a&=a-1) {
                int z=64*w+__builtin_ctzll(a);
                if(incompatiblePair(idx,z)) {next.bits[w]&=~(uint64_t(1)<<(z%64));--nnext;}
            }
            if(p+1+nnext<from) continue;
        }
        flip(g,t);
        Set newActive=active;
        if(growPacking(g,idx,p,newActive)) search(g,p+1,from,to,next,nnext,newActive);
        flip(g,t);
    }
}
// Consecutive geng records often have the same penultimate prefix.
const vector<int>& parentCandidates(const Graph &f) {
    static Graph previous;
    static int prevN=-1, prevLastBound=-1;
    static vector<int> possible;
    Graph h=f; int last=n-1;
    int lower=pop(f.a[last]);
    h.a[last]=0;
    for(int i=0;i<last;++i) h.a[i]&=~(1u<<last);
    // When the last vertex is maximum degree, one common old neighbour
    // of its two triangle mates is already a square-improving swap.
    int oldMax=0;
    for(int i=0;i<last;++i) oldMax=max(oldMax,pop(h.a[i]));
    int bound=lower>=oldMax?oldMax:0;
    if(prevN==n && h.a==previous.a && prevLastBound==bound) return possible;
    previous=h;prevN=n;prevLastBound=bound;possible.clear();
    int deg[15]={};
    for(int i=0;i<last;++i) deg[i]=pop(h.a[i]);
    deg[last]=bound;
    for(int z=0;z<nt;++z) {
        Tri t=triangles[z]; if(!fits(h,t)) continue;
        int v[]={t.i,t.j,t.h};bool ok=true;
        Mask unionCommon=0;int types=0;
        for(int i=0;i<3 && ok;++i) {
            Mask c=h.a[v[(i+1)%3]]&h.a[v[(i+2)%3]];types+=!!c;unionCommon|=c;
            for(;c;c&=c-1) if(deg[bit(c)]+1<deg[v[i]]+2) {ok=false;break;}
        }
        if(ok && (types<2 || pop(unionCommon)<=1)) possible.push_back(z);
    }
    return possible;
}
static uint16_t masks[16][57][36][15];
static int gateBase=0,gateGoal=0;
void loadGate(const char *file) {
    if(!file) return;
    ifstream in(file,ios::binary);int hdr[3];
    in.read(reinterpret_cast<char*>(hdr),sizeof(hdr));
    in.read(reinterpret_cast<char*>(masks),sizeof(masks));
    if(!in || in.peek()!=ifstream::traits_type::eof() || hdr[0]!=167 || hdr[1]<1 || hdr[2]>15) abort();
    gateBase=hdr[1];gateGoal=hdr[2];
}
bool permitted(const Graph &f,int m,int k) {
    int lo=0,hi=0;
    for(int v=0;v<n;++v) {
        unsigned ts=masks[n][m][k][pop(f.a[v])];
        if(!ts) return false;
        lo+=__builtin_ctz(ts); hi+=31-__builtin_clz(ts);
    }
    return lo<=3*k && 3*k<=hi;
}
void residual(Graph &f) {
    int m=f.edges(),from=max({low,0,(threshold-m+1)/2});
    Mask used=0; int matching=0;
    for(int i=0;i<n;++i) if(!(used&(1u<<i))&&(f.a[i]&~used)) {
        used|=(1u<<i)|(1u<<bit(f.a[i]&~used)); ++matching;
    }
    if(m>maxScore){++discarded;return;}
    int to=min({high,(maxScore-m)/2,(n*(n-1)/2-m)/3,m-matching+2*slack-2});
    if(!slack && n>gateBase && n<=gateGoal) {
        while(from<=to&&!permitted(f,m,from)) ++from;
        while(from<=to&&!permitted(f,m,to)) --to;
    }
    if(from>to) { ++discarded; return; }
    Set cand; int count=0;
    if(to>0) for(int idx:parentCandidates(f)) {
        Tri t=triangles[idx]; int i=t.i,j=t.j,h=t.h;
        if(!fits(f,t)) continue;
        Mask a=f.a[i]&f.a[j], b=f.a[j]&f.a[h], c=f.a[h]&f.a[i];
        if((!!a+!!b+!!c>=2)&&pop(a|b|c)>1) continue;
        // A degree-square-improving swap contradicts our extremal choice of remainder.
        auto improves=[&](Mask s,int w){
            for(;s;s&=s-1) if(pop(f.a[bit(s)])<pop(f.a[w])+2) return true;
            return false;
        };
        if(improves(a,h)||improves(b,i)||improves(c,j)) continue;
        cand.insert(idx); ++count;
    }
    if(from>count) return;
    base=f; ++serial;
    for(int i=0;i<n;++i) baseDegree[i]=pop(f.a[i]);
    makeAnchors(f,cand,count,from);
    search(f,0,from,to,cand,count,{});
}
int independence(const Graph &g,Mask avail) {
    if(!avail) return 0;
    int pivot=bit(avail);
    return max(1+independence(g,avail&~(g.a[pivot]|(1u<<pivot))),
               independence(g,avail&(avail-1)));
}
static int cells[106][36][16][16]{};
void collectCell(Graph &g) {
    int d=n,odd=0;
    for(int i=0;i<n;++i) {
        int degree=pop(g.a[i]); d=min(d,degree);odd+=degree%2;
    }
    int a=independence(g,(1u<<n)-1),m=g.edges();
    Graph unused=g; int lower=0;
    for(int i=0;i<n;++i) for(Mask a=unused.a[i]&~((2u<<i)-1);a;a&=a-1) {
        int j=bit(a);
        if(!(unused.a[i]&(1u<<j))) continue;
        Mask c=unused.a[i]&unused.a[j];
        if(c) {flip(unused,{i,j,bit(c)});++lower;}
    }
    int upper=(m-odd/2)/3;
    int current=100;
    for(int k=lower;k<=upper;++k) current=min(current,cells[m][k][d][a]-1);
    int b=m/2;
    if(current>=0) for(int i=0;i<n && b>current;++i) {
        Mask side=g.a[i]; int cross=0;
        for(Mask u=side;u;u&=u-1) cross+=pop(g.a[bit(u)]&~side);
        b=min(b,m-cross);
    }
    if(b<=current) return;
    b=mincut(g).cost;
    if(b<=current) return;
    int k=upper;while(k>lower&&!packs(g,k)) --k;
    int &v=cells[m][k][d][a]; v=max(v,b+1);
}
void printCells() {
        for(int m=0;m<=n*(n-1)/2;++m) for(int k=0;k<=m/3;++k)
            for(int d=0;d<n;++d) for(int a=1;a<=n;++a) if(cells[m][k][d][a])
                cout<<n<<" "<<m<<" "<<k<<" "<<d<<" "<<a<<" "<<cells[m][k][d][a]-1<<"\n";
 }
#ifdef LINK_GENG
extern "C" int run_geng(int,char**);
static int revMin,revMax;
static bool tableMode=false;
static long long prefixTests,prefixReject;
Graph fromNauty(const unsigned *rows,int j) {
    Graph g;
    for(int i=0;i<j;++i) {
        unsigned x=rows[i];
        // nauty's one-word 32-bit build stores vertex 0 in the high bit.
        while(x) { int h=__builtin_clz(x); g.a[i]|=1u<<h; x^=1u<<(31-h); }
    }
    return g;
}
bool prefixAllowed(const unsigned *rows,int j,int goal,int m,int degree) {
    int s=goal-j;
    // In a geng augmentation the last vertex has maximum degree. In particular
    // each added vertex has at least the maximum degree of the current prefix.
    int first=max(revMin,m+s*degree);
    int last=min(revMax,m+j*s+s*(s-1)/2);
    for(int f=first;f<=min(last,maxScore);++f) {
        for(int k=max({0,low,(threshold-f+1)/2});k<=min({high,(maxScore-f)/2,(goal*(goal-1)/2-f)/3,f-2});++k) {
            int minT=0,maxT=0, minD=0,maxD=0;
            for(int v=0;v<goal;++v) {
                int d0=v<j?pop(rows[v]):degree, d1=v<j?d0+s:goal-1;
                if(v==goal-1) d0=max(d0,(2*f+goal-1)/goal);
                unsigned allowed=0;int left=goal,right=-1;
                for(int d=d0;d<=d1;++d) if(masks[goal][f][k][d]) {
                    allowed|=masks[goal][f][k][d];left=min(left,d);right=d;
                }
                if(!allowed) {minT=1000;break;}
                minT+=__builtin_ctz(allowed);maxT+=31-__builtin_clz(allowed);
                minD+=left;maxD+=right;
            }
            if(minT<=3*k&&3*k<=maxT&&minD<=2*f&&2*f<=maxD) return true;
        }
    }
    return false;
}
extern "C" int prefix(const unsigned *rows,int j,int goal) {
    if(tableMode || j==goal || j<4) return 0;
    int remaining=goal-j, twice=0,degree=0;
    for(int i=0;i<j;++i) {int d=pop(rows[i]);twice+=d;degree=max(degree,d);}
    int m=twice/2;
    if(!slack && goal>gateBase && goal<=gateGoal && goal-j<=3 &&
       !prefixAllowed(rows,j,goal,m,degree)) {++prefixReject;return 1;}
    int freeEdges=remaining*remaining/4;
    if(m+remaining*j+freeEdges<revMin) { ++prefixReject; return 1; }
    // Only the edge lower bound matters here. Skip expensive tests in loose ranges.
    if(m+remaining*degree+freeEdges>=revMin) return 0;
    ++prefixTests;
    Graph g=fromNauty(rows,j);
    int alpha=independence(g,(1u<<j)-1);
    if(m+remaining*alpha+freeEdges<revMin) { ++prefixReject;return 1; }
    return 0;
}
extern "C" void receive(FILE*,unsigned *rows,int j) {
    ++inputs;
    if(n!=j) { n=j;initSets(); }
    Graph g=fromNauty(rows,j); if(tableMode) collectCell(g); else residual(g);
}
int main(int argc,char **argv) {
    if(argc==4 && string(argv[1])=="--cells") {
        tableMode=true; char options[]="-q";
        char *args[]={argv[0],options,argv[2],argv[3],nullptr};
        auto start=chrono::steady_clock::now();
        int rc=run_geng(4,args);printCells();
        cerr<<"inputs="<<inputs<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
        return rc||!cout;
    }
    if(argc!=9) {cerr<<"usage: run N fmin fmax shard threshold slack low high\n";return 2;}
    loadGate(getenv("RESIDUAL_GATE"));
    if(const char *arg=getenv("RESIDUAL_MAX_SCORE"))maxScore=stoi(arg);
    revMin=stoi(argv[2]);revMax=stoi(argv[3]); threshold=stoi(argv[5]);slack=stoi(argv[6]);
    low=stoi(argv[7]);high=stoi(argv[8]);
    string range=string(argv[2])+":"+argv[3]; char options[]="-tq";
    char *args[]={argv[0],options,argv[1],range.data(),argv[4],nullptr};
    auto start=chrono::steady_clock::now(); int rc=run_geng(5,args);
    cerr<<"inputs="<<inputs<<" prefix_tests="<<prefixTests<<" prefix_reject="<<prefixReject
        <<" discarded="<<discarded<<" nodes="<<nodes<<" hits_before_isomorphism="<<hits
        <<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
    return rc;
}
#else
int main(int argc,char **argv) {
    if(argc!=6) { cerr<<"usage: residual residual|brute|cells threshold slack low high\n"; return 2; }
    string mode=argv[1]; threshold=stoi(argv[2]);slack=stoi(argv[3]);
    low=stoi(argv[4]);high=stoi(argv[5]); string s;
    auto start=chrono::steady_clock::now();
    while(getline(cin,s)) {
        int prev=n; Graph g=read6(s); ++inputs; if(prev!=n) initSets();
        if(mode=="cells") {
            collectCell(g);
        } else if(mode=="residual") residual(g);
        else if(mode=="brute") {
            int b=mincut(g).cost, r=0;
            while(packs(g,r+1)) ++r;
            if(r>=low&&r<=high&&b>2*r-slack&&g.edges()-r>=threshold) hit(g,r);
        } else return 2;
    }
    if(mode=="cells") printCells();
    cerr<<"inputs="<<inputs<<" discarded="<<discarded<<" nodes="<<nodes
        <<" hits_before_isomorphism="<<hits<<" seconds="
        <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
}
#endif
