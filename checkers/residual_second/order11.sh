#!/bin/bash
set -euo pipefail
python3 src/cellbatch.py 11 360
./envelope 11 15 logs/envelope/gate11 < logs/envelope/base11/exact.dat > logs/envelope/from11 2> logs/envelope/from11.log
python3 - <<'PY'
def cells(name):
    result={}
    for line in open(name):
        *key,b = map(int,line.split())
        result[tuple(key)] = b
    return result
exact=cells("logs/envelope/base11/exact.dat")
pred=cells("logs/envelope/from10")
assert all(pred.get(cell,-100)>=b for cell,b in exact.items())
print(f"checked {len(exact)} exact order-eleven cells against the order-ten transfer")
PY
bash src/build.sh nauty2_8_9
mkdir -p control_stage2
ln -sf ../run control_stage2/run
ln -sf ../reference control_stage2/reference
(cd control_stage2 && env -u RESIDUAL_GATE -u RESIDUAL_MAX_SCORE CHECK_SCORE_WINDOW=1 bash ../src/controls.sh ../nauty2_8_9)
mkdir -p logs/controls_stage2
cp -R control_stage2/logs/controls/. logs/controls_stage2/
for name in n13 n14dense n15dense n12 n10 n11; do
    python3 src/summarize.py "$name" > "logs/$name/summary.txt"
done
