// Independent full-graph control for small-order censuses and independent checks of individual hits.
#include <algorithm>
#include <array>
#include <map>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
#include <chrono>
using namespace std;
using Edges=__uint128_t;
bool find_pack(const vector<Edges>& ts,int i,Edges used,int want) {
    if(!want) return true;
    for(;i+want<=int(ts.size());++i)
        if(!(used&ts[i]) && find_pack(ts,i+1,used|ts[i],want-1)) return true;
    return false;
}
int main(int argc,char **argv) {
    bool profiles=argc==2 && string(argv[1])=="--cells";
    if(!profiles && argc!=1 && argc!=5) return 2;
    int threshold=argc==5?stoi(argv[1]):0, slack=argc==5?stoi(argv[2]):0;
    int low=argc==5?stoi(argv[3]):0,high=argc==5?stoi(argv[4]):35;
    map<array<int,5>,int> table;
    auto start=chrono::steady_clock::now(); string s; long long inputs=0,hits=0;
    while(getline(cin,s)) {
        ++inputs; int n=s[0]-63,p=0,m=0; if(n<1||n>15) abort();
        Edges e[15][15]={}; unsigned ends[105]={}; vector<Edges> ts;
        for(int j=1;j<n;++j) for(int i=0;i<j;++i,++p)
            if((s[1+p/6]-63)&(32>>(p%6))) {
                e[i][j]=Edges(1)<<p; ends[m++]=(1u<<i)|(1u<<j);
                for(int h=0;h<i;++h) if(e[h][i]&&e[h][j]) ts.push_back(e[h][i]|e[h][j]|e[i][j]);
            }
        int b=m;
        for(int mask=0;mask<(1<<(n-1));++mask) {
            int cost=0;
            for(int j=0;j<m && cost<b;++j) {
                unsigned x=mask&ends[j]; cost+=(!x||x==ends[j]);
            }
            if(cost<b) b=cost;
        }
        if(profiles) {
            unsigned adjacency[15]{};
            for(int j=0;j<m;++j) {
                unsigned pair=ends[j];int x=__builtin_ctz(pair);
                adjacency[x]|=pair^(1u<<x);
                adjacency[__builtin_ctz(pair&(pair-1))]|=1u<<x;
            }
            int delta=n,alpha=0;
            for(int i=0;i<n;++i)delta=min(delta,__builtin_popcount(adjacency[i]));
            for(unsigned set=1;set<(1u<<n);++set) {
                int size=__builtin_popcount(set);if(size<=alpha)continue;
                bool independent=true;
                for(unsigned vs=set;vs;vs&=vs-1)
                    if(adjacency[__builtin_ctz(vs)]&set){independent=false;break;}
                if(independent)alpha=size;
            }
            int r=0;
            while(find_pack(ts,0,0,r+1))++r;
            auto &best=table[{n,m,r,delta,alpha}];best=max(best,b);
            continue;
        }
        if(find_pack(ts,0,0,(b+slack+1)/2)) continue;
        int r=(b+slack-1)/2; while(!find_pack(ts,0,0,r)) --r;
        if(r<low||r>high||m-r<threshold) continue;
        cout<<s<<" "<<r<<" "<<m-r<<"\n"; ++hits;
    }
    for(auto const& entry:table) {
        for(int x:entry.first)cout<<x<<" ";
        cout<<entry.second<<"\n";
    }
    cerr<<"inputs="<<inputs<<" hits="<<hits<<" seconds="
        <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
}
