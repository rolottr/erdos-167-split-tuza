#!/bin/bash
set -euo pipefail
export LC_ALL=C
first_source=${1:?directory containing the source files of the earlier revision}
tar xzf nauty.tar.gz
(cd nauty2_8_9 && ./configure > ../configure.log && make -j6 geng labelg > ../make.log)
bash "$first_source/build.sh" nauty2_8_9
bash "$first_source/controls.sh" nauty2_8_9
bash src/envelope.sh
export RESIDUAL_GATE=logs/envelope/gate10
python3 src/batch.py n13 13 14 42 36 360
python3 src/batch.py n14dense 14 36 49 43 90
python3 src/batch.py n15dense 15 43 56 50 90
python3 src/batch.py n12 12 12 36 30 180
python3 src/batch.py n10 10 9 25 21 6
python3 src/batch.py n11 11 10 30 26 12
bash src/order11.sh
export RESIDUAL_GATE=logs/envelope/gate11
python3 src/batch.py n14weak 14 22 35 46 720
python3 src/batch.py n15mid 15 34 42 53 360
python3 src/batch.py n15f31 15 31 33 53 480
python3 src/batch.py n15all29 15 29 30 51 480
python3 src/batch.py n15low27 15 27 28 51 480
python3 src/batch.py n15low25 15 25 26 51 480
python3 src/score_windows.py
python3 src/profile_limits.py
python3 src/verify_counts.py > logs/burnside.tsv
cmp logs/controls_stage2/independent8 logs/envelope/exact8
cmp logs/controls_stage2/independent9 logs/envelope/exact9
