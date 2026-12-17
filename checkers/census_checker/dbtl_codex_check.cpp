#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <string>
using namespace std;
using Mask = uint64_t;
int n, pairs;
Mask edge[11][11], through[55][9], mono[1024], star[11];
int countBits(Mask e) { return __builtin_popcountll(e); }

void init(int order) {
    if (order < 3 || order > 11) exit(2);
    n = order;
    pairs = 0;
    for (int j=0; j<n; ++j) {
        star[j]=0;
        for (int i=0; i<j; ++i)
            edge[i][j]=edge[j][i]=Mask(1)<<pairs++;
    }
    for (int j=0; j<n; ++j) for (int i=0; i<j; ++i) {
        star[i]|=edge[i][j];
        star[j]|=edge[i][j];
        int t=0;
        for (int k=0; k<n; ++k) if (k!=i && k!=j)
            through[__builtin_ctzll(edge[i][j])][t++]=edge[i][k]|edge[j][k];
    }
    for (int a=0; a<(1<<(n-1)); ++a) {
        mono[a]=0;
        for (int j=0; j<n; ++j) for (int i=0; i<j; ++i)
            if (!(((a>>i)^(a>>j))&1)) mono[a]|=edge[i][j];
    }
}

int bip(Mask e) {
    int b=55;
    for (int a=0; a<(1<<(n-1)); ++a) b=min(b,countBits(e&mono[a]));
    return b;
}

// Either use the first remaining edge with one common neighbor, or discard it.
bool pack(Mask e, int need) {
    while (countBits(e)>=3*need) {
        auto row=through[__builtin_ctzll(e)];
        e &= e-1;
        for (int i=0; i<n-2; ++i) {
            Mask p=row[i];
            if ((e&p)==p && (need==1 || pack(e^p,need-1))) return true;
        }
    }
    return false;
}

int maximum(Mask e) {
    int odd=0, m=countBits(e);
    for (int i=0; i<n; ++i) odd+=countBits(e&star[i])%2;
    for (int r=(m-odd/2)/3; r>0; --r) {
        if (!odd && m!=3*r && m-3*r<3) continue;
        if (pack(e,r)) return r;
    }
    return 0;
}

bool cover(Mask e,int budget) {
    for (Mask f=e; f; f&=f-1) {
        int j=__builtin_ctzll(f);
        for (int i=0; i<n-2; ++i) {
            Mask p=through[j][i];
            if ((p&e)!=p) continue;
            if (!budget) return false;
            for (p|=Mask(1)<<j; p; p&=p-1)
                if (cover(e^(p&-p),budget-1)) return true;
            return false;
        }
    }
    return true;
}

string graph6(Mask e) {
    string s(1,char(63+n));
    for (int j=0; j<pairs; j+=6) {
        int c=0;
        for (int i=0; i<6; ++i) c=2*c+((e>>(i+j))&1);
        s+=char(63+c);
    }
    return s;
}

void emit(Mask e, int b, int nu) {
    int m=countBits(e), t=max(nu,m-n*n/4);
    while (t<b && !cover(e,t)) ++t;
    cout << graph6(e) << ' ' << m << ' ' << b << ' ' << nu << ' ' << t << ' ' << (2*m>pairs) << '\n';
}

#ifdef CENSUS
extern "C" int generate(int,char**);
int hist[26], denseHist[26], failures, tight, nearOne;
bool mixedPack(Mask inside, Mask cross, int need) {
    while (countBits(inside)>=need && countBits(cross)>=2*need) {
        auto row=through[__builtin_ctzll(inside)];
        inside &= inside-1;
        for (int i=0; i<n-2; ++i) {
            Mask p=row[i];
            if ((cross&p)==p && (need==1 || mixedPack(inside,cross^p,need-1))) return true;
        }
    }
    return false;
}

long long cuts, misses;
int someBad, allBad;
void probe(Mask e,int b) {
    bool found=false, bad=false;
    for (int i=0; i<(1<<(n-1)); ++i) {
        Mask f=e&mono[i];
        if (countBits(f)!=b) continue;
        ++cuts;
        if (!b || mixedPack(f,e^f,(b+1)/2)) found=true;
        else {
            if (!misses) cerr << "miss " << graph6(e) << ' ' << i << '\n';
            ++misses;
            bad=true;
        }
    }
    someBad+=bad;
    allBad+=!found;
}

extern "C" void visit(FILE*, unsigned *g, int k) {
    if (!n) init(k);
    Mask e=0;
    for (int j=1; j<n; ++j) {
        unsigned a=g[j]>>(32-j);
        for (; a; a&=a-1) e|=edge[j][j-1-__builtin_ctz(a)];
    }
    int b=bip(e);
    bool dense=2*countBits(e)>pairs;
    ++hist[b];
    if (dense) {
        ++denseHist[b];
        probe(e,b);
    }
    // This cutoff excludes both gaps 0 and 1. No censored value is exported.
    if (n>7 && countBits(e)!=pairs && pack(e,(b+1)/2+1)) return;
    int nu=maximum(e), gap=2*nu-b;
    if (dense) {
        failures+=gap<0;
        tight+=gap==0 && nu>0;
        nearOne+=gap==1;
    }
    if (n<=7 || gap<=1 || countBits(e)==pairs) emit(e,b,nu);
}
int main(int argc,char **argv) {
    int rc=generate(argc,argv);
    if (rc || !n) return 1;
    cout << "mixed " << cuts << ' ' << misses << ' ' << someBad << ' ' << allBad << '\n';
    cout << "counts " << failures << ' ' << tight << ' ' << nearOne << '\n';
    for (auto h:{hist,denseHist}) {
        cout << "hist";
        for (int i=0; i<=pairs-n*n/4; ++i) cout << ' ' << h[i];
        cout << '\n';
    }
}
#else
int main() {
    string s;
    while (cin>>s) {
        init(s.front()-63);
        if (int(s.size())!=1+(pairs+5)/6) return 2;
        Mask e=0;
        for (int i=0; i<pairs; ++i)
            if (((s[1+i/6]-63)>>(5-i%6))&1) e|=Mask(1)<<i;
        if (graph6(e)!=s) return 2;
        emit(e,bip(e),maximum(e));
    }
    return cin.eof()?0:2;
}
#endif
