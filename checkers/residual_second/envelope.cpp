#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
constexpr int invalid=-100;
struct State { int8_t a[16][16]; };
State ub[16][106][36];
static uint16_t masks[16][57][36][15];
int choose2(int n){return n*(n-1)/2;}
// Maximum upper bound over predecessor cells; absent cells have a negative sentinel.
int query(int n,int m,int lo,int hi,int dl,int dh,int al,int ah) {
    if(m<0||m>choose2(n)) return invalid;
    int val=invalid;
    lo=max(lo,0);hi=min(hi,m/3);
    dl=max(dl,0);dh=min(dh,2*m/n);al=max(al,1);ah=min(ah,n-dl);
    for(int k=lo;k<=hi;++k) for(int d=dl;d<=dh;++d) for(int a=al;a<=ah;++a)
        val=max(val,int(ub[n][m][k].a[d][a]));
    return val;
}
struct Type { int deg,t,b; };
struct Pt {
    int x,y;
    bool operator<(Pt q)const{return x<q.x||(x==q.x&&y<q.y);}
};
int cross(Pt a,Pt b,Pt c) {return (b.x-a.x)*(c.y-a.y)-(b.y-a.y)*(c.x-a.x);}
vector<Pt> hull(vector<Pt> pts) {
    sort(pts.begin(),pts.end());if(pts.size()<2)return pts;
    vector<Pt> h;
    for(int pass=0;pass<2;++pass){
        int l=h.size();
        for(auto p:pts) {
            while(int(h.size())>=l+2&&cross(h[h.size()-2],h.back(),p)<=0) h.pop_back();
            h.push_back(p);
        }
        h.pop_back();reverse(pts.begin(),pts.end());
    }
    return h;
}
bool inside(const vector<Pt>& h,int x,int y,int den) {
    if(h.empty())return false;
    int xmin=100,xmax=-100,ymin=100,ymax=-100;
    for(int i=0;i<int(h.size());++i) {
        Pt a=h[i],b=h[(i+1)%h.size()];
        if((b.x-a.x)*(y-den*a.y)<(b.y-a.y)*(x-den*a.x))return false;
        xmin=min(xmin,a.x);xmax=max(xmax,a.x);ymin=min(ymin,a.y);ymax=max(ymax,a.y);
    }
    return xmin*den<=x&&x<=xmax*den&&ymin*den<=y&&y<=ymax*den;
}
// D is the full degree and t the number of packed triangles incident to a vertex.
// Test all possible types under the specified minimum degree and independence number.
int bound(int n,int m,int k,int delta,int alpha) {
    const int f=m-3*k;
    int cap=min({(n-1)*(n-1)/4,m-alpha*delta,choose2(n-alpha),(m-min(delta,n/2))/2});
    if(f) cap=min(cap,query(n,m-1,k,k,delta-1,delta,alpha,alpha+1)+1);
    if(k) cap=min(cap,query(n,m-3,k-1,k-1,delta-2,delta,alpha,alpha+2)+3);
    if(cap<0)return invalid;
    vector<Type> types;
    for(int D=delta;D<n;++D) for(int t=0;t<=min(D/2,k);++t) {
        int d=D-2*t;
        if(d>f)continue;
        int mm=max({t,(D-alpha+1)/2,min(D/2,D+delta-n)});
        if(mm>k)continue;
        int dh=D>delta?delta:n-2;
        // Delete the vertex and ell disjoint opposite edges in its neighbourhood.
        auto proj=[&](int ell,int lo,int hi,int alphaLow){
            int x=query(n-1,m-D-ell,lo,hi,delta-1-int(ell>0),dh,max(alphaLow,alpha-1),alpha+ell);
            return x+D/2+ell;
        };
        // Keeping the triangles of the original packing that avoid the vertex is exact
        // after removing all t of their opposite-edge counterparts.
        int val=min(cap,proj(t,k-t,k-t,1));
        for(int ell=0;val>=0&&ell<=mm;++ell)
            val=min(val,proj(ell,k-t-ell,k-ell,1));
        if(val<0)continue;
        int maxVal=invalid;
        for(int mu=mm;mu<=min(D/2,k);++mu)
            maxVal=max(maxVal,proj(mu,k-t-mu,k-mu,D-2*mu));
        val=min(val,maxVal);
        if(val>=0) types.push_back({D,t,val});
    }
    // A real graph supplies n types with total degrees 2m and triangle incidences 3k.
    // Separate one minimum-degree vertex; the other n-1 types must pass the hull test.
    for(int b=cap;b>=k;--b) {
        vector<Pt> pts,ind;
        for(auto v:types) if(v.b>=b) {
            pts.push_back({v.deg,v.t});
            if(v.deg<=n-alpha)ind.push_back({v.deg,v.t});
        }
        if(ind.empty()) continue;
        int minT=99,minD=99,minF=99,maxF=-1;
        for(auto a:ind){minT=min(minT,a.y);minD=min(minD,a.x);minF=min(minF,a.x-2*a.y);maxF=max(maxF,a.x-2*a.y);}
        if(minT*alpha>k || minD*alpha>m-b || minF*alpha>f || maxF*alpha<f-(n-alpha)*(n-alpha)/4)continue;
        auto hp=hull(pts);
        for(auto v:pts) if(v.x==delta&&inside(hp,2*m-v.x,3*k-v.y,n-1)) {
            if(b>2*k) for(auto w:types) if(w.b>2*k)
                masks[n][f][k][w.deg-2*w.t]|=uint16_t(1u<<w.t);
            return b;
        }
    }
    return invalid;
}
int main(int argc,char**argv){
    fill(reinterpret_cast<int8_t*>(ub),reinterpret_cast<int8_t*>(ub)+sizeof(ub),int8_t(invalid));
    if(argc!=3 && argc!=4)return 2;
    int base=atoi(argv[1]),goal=atoi(argv[2]);
    int n,m,k,d,a,b;
    while(cin>>n>>m>>k>>d>>a>>b) {if(n!=base)abort();ub[n][m][k].a[d][a]=max(int(ub[n][m][k].a[d][a]),b);}
    for(n=base+1;n<=goal;++n) {
        for(m=0;m<=choose2(n);++m) for(k=0;3*k<=m;++k) {
            int f=m-3*k;if(f>n*n/4)continue;
            for(d=0;d<=2*m/n;++d)for(a=1;a<=n-d;++a) {
                if(choose2(a)+m>choose2(n))continue;
                int u=bound(n,m,k,d,a);ub[n][m][k].a[d][a]=u;
                if(u>=0)cout<<n<<" "<<m<<" "<<k<<" "<<d<<" "<<a<<" "<<u<<"\n";
            }
        }
        cerr<<"completed "<<n<<"\n";
    }
    if(argc==4) {
        ofstream out(argv[3],ios::binary);
        int header[]={167,base,goal};
        out.write(reinterpret_cast<const char*>(header),sizeof(header));
        out.write(reinterpret_cast<const char*>(masks),sizeof(masks));
        out.close();if(!out)return 1;
    }
    if(!cout)return 1;
}
