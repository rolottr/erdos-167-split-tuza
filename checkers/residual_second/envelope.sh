#!/bin/bash
set -euo pipefail
mkdir -p logs/envelope
c++ -std=c++17 -O3 -march=native src/envelope.cpp -o envelope
for n in 8 9; do
    { nauty2_8_9/geng -q "$n" | ./residual cells 0 0 0 35 > "logs/envelope/exact$n"; } 2> "logs/envelope/exact$n.log"
done
./envelope 8 9 logs/envelope/gate8 < logs/envelope/exact8 > logs/envelope/bound9 2> logs/envelope/bound9.log
./envelope 9 15 < logs/envelope/exact9 > logs/envelope/bound15 2> logs/envelope/bound15.log
python3 - <<'PY'
def load(path):
    table={}
    for line in open(path):
        n,m,k,d,a,b=map(int,line.split())
        table[n,m,k,d,a]=b
    return table
exact=load("logs/envelope/exact9")
bound=load("logs/envelope/bound9")
assert all(bound.get(cell,-100)>=b for cell,b in exact.items())
upper=load("logs/envelope/bound15")
with open("logs/envelope/summary.tsv","w") as out:
    print("order\ttest\tpacking\tmin_f\tmax_f",file=out)
    for n in range(10,16):
        for test,L in (("W",n*(n-1)//4+1),("S",(n-1)**2//4+2)):
            for k in range(36):
                fs=[m-3*k for (j,m,r,d,a),b in upper.items() if j==n and r==k and m-k>=L and b>2*k]
                if fs: print(n,test,k,min(fs),max(fs),sep="\t",file=out)
PY
python3 src/cellbatch.py 10 60
./envelope 10 15 logs/envelope/gate10 < logs/envelope/base10/exact.dat > logs/envelope/from10 2> logs/envelope/from10.log
RESIDUAL_GATE=logs/envelope/gate8 ./run 9 0 20 0/1 0 0 0 35 > logs/envelope/gate-control.out 2> logs/envelope/gate-control.log
awk '{print $1}' logs/envelope/gate-control.out | nauty2_8_9/labelg -q | sort -u > logs/envelope/gate-control.iso
cmp logs/envelope/gate-control.iso logs/controls/n9.brute.iso
python3 - <<'PY'
def cells(name):
    result={}
    for line in open(name):
        *key,b = map(int,line.split())
        result[tuple(key)] = b
    return result
exact=cells("logs/envelope/base10/exact.dat")
pred=cells("logs/envelope/bound15")
assert all(pred.get(cell,-100)>=b for cell,b in exact.items())
print(f"checked {len(exact)} exact order-ten cells against the order-nine transfer")
PY
