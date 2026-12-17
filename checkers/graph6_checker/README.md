# graph6 checker (first implementation)

Written by Claude Opus 5.5 from the definitions. Source: development branch `front-167-split`, commit `7f3ba91` (file `experiments/front_167_split/dbtl_check.c`, unchanged; `dbtl_reference.py`, unchanged).

## Files

| File | Content |
|---|---|
| `dbtl_check.c` | The checker. Reads graph6 lines on standard input, $k \le 11$. |
| `dbtl_reference.py` | Slow brute force in pure Python ($k \le 7$): all $2^k$ vertex colourings, exact packing search. |
| `build.sh` | `cc -O2 -o dbtl_check dbtl_check.c` |
| `run_order.sh` | Runs one order and compares with `../expected_counts.tsv`, `../expected_tau_hist.txt` and the stream checksums. |
| `controls.sh` | Planted-violation tests and the comparison with `dbtl_reference.py`. |
| `results/SHA256_geng_streams.txt` | SHA-256 of each `geng` output stream (dense graphs), $k \le 11$, recorded at the source commit. |
| `results/order11_rerun.txt` | The 32 per-class outputs of the order-11 run with `-t`, made for this release. |

## What the program does

For each graph it computes $\tau_{\mathrm{bip}}$ exactly by a Gray-code walk over all $2^{k-1}$ bipartitions (the last vertex is fixed on one side), updating the number of monochromatic edges at each flip. It then decides by an exact branching search whether a packing of $\lceil \tau_{\mathrm{bip}}/2 \rceil$ edge-disjoint triangles exists. If not, the graph is a violation and is printed as `VIOLATION`. With `-t` it also decides equality: when $\tau_{\mathrm{bip}}$ is even it tests for a packing of $\tau_{\mathrm{bip}}/2 + 1$ triangles. With `-a` sparse graphs are checked too (used only by the controls). By default sparse graphs are skipped.

Output: one `SUMMARY` line (`total_read`, `dense`, `violations`, `tight` (all equality cases, including $\tau_{\mathrm{bip}} = 0$), `tight_nonzero`, `max_tau_bip`), one `TAU_HIST` line, and a `TIGHT` line per non-trivial equality case when `-t` is given.

## Commands

```sh
../fetch_nauty.sh && ./build.sh
./controls.sh                     # planted violations and reference comparison, k = 3..7
for k in 1 2 3 4 5 6 7 8 9; do ./run_order.sh $k; done
./run_order.sh 10 4               # 6 classes, 4 at a time
./run_order.sh 11 4               # 32 classes, 4 at a time
```

By hand, the order-11 run is `for r in $(seq 0 31); do geng -q 11 28:55 $r/32 | ./dbtl_check -t; done`, summing the `SUMMARY` lines.

## Planted-violation tests (`controls.sh`)

- The 5-cycle $C_5$ (graph6 `Dhc`) has $\tau_{\mathrm{bip}} = 1$ and $\nu_3 = 0$. With `-a` it must be printed as a violation.
- With `-a`, on all graphs with $k = 3, \dots, 7$, the checker must report 0, 0, 1, 3 and 19 violations, none of them dense.
- On the same 1,249 graphs, the sets of violations and of non-trivial equality cases must equal those computed by `dbtl_reference.py`.

## Expected counts and the order-11 correction

See `../README.md`. The first order-11 run at the source (32 classes, about 6 minutes on 4 processes) was made without `-t` and printed `tight=0`, which is not a count. The rerun with `-t` for this release (`results/order11_rerun.txt`) gives 509,498,932 dense graphs, 0 violations, 11 equality cases of which 5 are non-trivial, and the expected histogram. It took 445 s of wall time on 4 processes of a shared Linux server.
