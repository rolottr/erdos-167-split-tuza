# Census checker (third implementation)

Written by Codex (GPT-6). Source: development branch `wt/agent-a`, commit `7880686` (file `experiments/deep_167/agent_a_r1/dbtl_codex_check.cpp` and the recorded outputs, unchanged). This program is not a blind replication: by its author's report it was written without the first implementation's C code, but with access to the first implementation's Python reference, result summary and Lean bridge, and it was compared against that summary. It comes from the same model family as the callback checker.

## Files

| File | Content |
|---|---|
| `dbtl_codex_check.cpp` | The checker. Built with `-DCENSUS` it is linked into `geng` (whose `main` is renamed) and takes `geng`'s arguments. |
| `build.sh` | Builds `./scan` (needs `../fetch_nauty.sh` first and a C++17 compiler). Same flags as at the source, except that `-march=native` is dropped. |
| `run_order.sh` | Runs one order with the recorded `geng` arguments and residue classes, compares the output byte for byte with `results/slices.json` and the counts with `../expected_counts.tsv`. |
| `verify_certificates.py` | Written for this release. Checks the witness files below and recomputes the optima, standard library only. |
| `SHA256SUMS` | The source's SHA-256 lines for the files shipped here (the source list also covers files not shipped). |
| `results/slices.json` | The recorded run, per class: every graph with $2\nu_3 - \tau_{\mathrm{bip}} \le 1$ (graph6, $m$, $\tau_{\mathrm{bip}}$, $\nu_3$, $\tau_3$, density bit), then counts and two histograms. |
| `results/tight_dense_witnesses.json` | The 52 dense graphs on at most 11 vertices with $\tau_{\mathrm{bip}} = 2\nu_3 > 0$, each with a cut $A$, a packing $P$ and a triangle cover $S$. |
| `results/maximum_witnesses.json` | One graph per order 3 to 11 with the largest $\tau_{\mathrm{bip}}$. |
| `results/crosscheck_counts.json` | The per-order counts of the recorded run. |

## What the program does

For each graph from `geng` it computes $\tau_{\mathrm{bip}}$ as the minimum, over all $2^{k-1}$ cuts with the last vertex fixed, of the number of edges inside a side (precomputed masks). For $k > 7$ it first looks for a packing of $\lfloor \tau_{\mathrm{bip}}/2 \rfloor + 1$ triangles. If one exists the graph satisfies DBTL with slack at least 2 and is not recorded. Otherwise it computes $\nu_3$ exactly: it tries packing sizes downwards from the bound $3\nu_3 \le m - (\text{number of odd-degree vertices})/2$, where the packing search either packs the lowest remaining edge with one common neighbour or discards it. Violations are counted as $2\nu_3 < \tau_{\mathrm{bip}}$ on dense graphs. Recorded graphs also get $\tau_3$ by an exact cover search.

## Commands

```sh
../fetch_nauty.sh && ./build.sh
for k in 3 4 5 6 7 8 9; do ./run_order.sh $k; done
./run_order.sh 10 4       # 4 classes
./run_order.sh 11 4       # 32 classes, 4 at a time
python3 verify_certificates.py
shasum -a 256 -c SHA256SUMS
```

## The witnesses

`verify_certificates.py` decodes each graph6 string, checks the edge list, checks that $A$ has exactly $\tau_{\mathrm{bip}}$ monochromatic edges, that $P$ has $\nu_3$ pairwise edge-disjoint triangles of the graph and that $S$ has $\tau_3$ edges meeting every triangle. It then recomputes $\tau_{\mathrm{bip}}$ over all cuts, and for the 52 equality cases also $\nu_3$ and $\tau_3$ by exact searches, and checks the number of equality cases per order against `../expected_counts.tsv`. This shows that the 52 listed graphs are equality cases. It does not show that the list is complete or that the other graphs satisfy DBTL: that comes from the enumeration.
