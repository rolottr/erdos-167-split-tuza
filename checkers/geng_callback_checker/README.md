# Callback checker (second implementation)

Written by Codex (GPT-6) from the definitions, without reading the first implementation. Source: development branch `recheck-167-codex`, commit `6e44364` (files `experiments/recheck_167/check.c` and `verify_tight.py`, unchanged; the outputs in `results/` are copied unchanged from that commit).

## Files

| File | Content |
|---|---|
| `check.c` | The checker, compiled into nauty's `geng` as its output procedure (`-DOUTPROC=check_graph -DSUMMARY=summary`). |
| `verify_tight.py` | Recomputes, in Python, the cut and packing optima of the recorded equality cases. |
| `build.sh` | Compiles `check.c` with `geng.c` and the nauty objects (needs `../fetch_nauty.sh` first). Same flags as at the source, except that `-march=native` is dropped. |
| `run_order.sh` | Runs one order and compares with `../expected_counts.tsv`. |
| `controls.sh` | Planted-violation tests. |
| `results/small_runs.txt` | Source run, orders 1 to 10 and the $K_4$ mutant. |
| `results/order11.txt` | Source run, order 11 in 4 residue classes. |
| `results/order11_witnesses.txt` | Order 11 again, printing the equality cases as edge masks. |
| `results/all_graph_controls.txt` | Source run, all graphs (sparse included) for orders 3 to 7. |

## What the program does

`./check` takes `geng`'s arguments. For each generated graph it skips sparse graphs (unless `DBTL_ALL` is set), computes a greedy triangle packing of size $L$, and scans all $2^{k-1}$ cuts through precomputed masks of monochromatic pairs. If some cut costs less than $2L$ the graph satisfies DBTL strictly. Otherwise it takes $\tau_{\mathrm{bip}}$ as the minimum over all cuts and searches exactly for a packing of $\lfloor \tau_{\mathrm{bip}}/2 \rfloor + 1$ triangles. If none exists, equality holds when $\tau_{\mathrm{bip}}$ is even and a packing of $\tau_{\mathrm{bip}}/2$ triangles exists; every other case is counted as a violation and printed on standard error. Output: `generated`, `dense`, `positive_tight`, `zero_tight`, `violations`.

## Commands

```sh
../fetch_nauty.sh && ./build.sh
./controls.sh
for k in 1 2 3 4 5 6 7 8 9; do ./run_order.sh $k; done
./run_order.sh 10 4      # all graphs on 10 vertices, 4 classes in parallel
./run_order.sh 11 4      # dense graphs on 11 vertices (edge range 28:55), 4 classes in parallel
python3 verify_tight.py results/order11_witnesses.txt
```

## Planted-violation tests (`controls.sh`)

- `DBTL_MUTANT=1` replaces the factor 2 by 1, so the checker tests $\tau_{\mathrm{bip}} \le \nu_3$. On $K_4$ ($\tau_{\mathrm{bip}} = 2$, $\nu_3 = 1$) it must report one violation.
- `DBTL_ALL=1` checks sparse graphs too. On all graphs with $k = 3, \dots, 7$ the triples (positive tight, zero tight, violations) must be (0, 3, 0), (1, 7, 0), (3, 13, 1), (11, 35, 3) and (56, 88, 19). The violations are sparse graphs such as $C_5$. These counts match the first implementation's `-a` runs.

`verify_tight.py` recomputes the two optima from the edge masks of the five order-11 equality cases. It checks that these five graphs are equality cases. It does not check that there are no others.
