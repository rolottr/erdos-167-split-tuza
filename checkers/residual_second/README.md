# Residual statement at orders 10 to 15: second program

This is the second of two programs that checked the residual statement R($n$):

> for every graph $J$ on $n$ vertices, with $m = |E(J)|$, $r = \nu_3(J)$ the largest number of pairwise edge-disjoint triangles and $b$ the least number of edges whose deletion leaves a bipartite graph, if $2(m - r) > \binom{n}{2}$ then $b \le 2r$.

It checked orders 10 to 15 and found no violation. The residual statement is the hypothesis of the Lean theorem `split_graph_tuza_of_residual` (`Erdos167Split/ResidualReduction.lean`). The top-level `README.md`, section "Orders 13, 14 and 15 by computation", says what the two programs found, what they share, which ranges were re-run without the parameter table, and which were not. The program is not certified in Lean, and its pruning rules and parameter table have not been verified by anyone else.

## What it is

Every graph is a maximum packing of $k$ edge-disjoint triangles plus a triangle-free remainder $F$; with $f = e(F)$ this gives $m = f + 3k$ and $m - r = f + 2k$. The program takes every triangle-free graph $F$ from nauty 2.8.9 `geng -t`, restricted to a range of $f$ and to one residue class, and searches all sets of triangles that can be added on the non-edges of $F$ and could produce a graph with $b > 2r$ and $m - r$ at least a threshold. It reports each such graph as a line `graph6 r score`. A hit is decided by an exact minimum over all $2^{n-1}$ cuts. The search is pruned by rules whose argument is prose in the author's notes, which are not part of this repository. One of these is a parameter table: an upper bound on $b$ for each combination of order, edge count, packing number, minimum degree and independence number, lifted from exact tables at orders 8 to 11. It is read from the file named by the environment variable `RESIDUAL_GATE`; without that variable the program runs without the table.

The 16 source files are the author's, unchanged except for one usage message in `run_all.sh` that named an internal revision of the author's development tree.

| File | Content |
|---|---|
| `residual.cpp` | The search. With `-DLINK_GENG` it is linked into `geng` as its prefix and output callbacks (`./run`); without it, it reads graph6 lines (`./residual`). |
| `reference.cpp` | The brute-force reference for the controls: every graph from stock `geng`, exact cut and packing by enumeration. |
| `envelope.cpp`, `envelope.sh`, `cellbatch.py` | Build and lift the parameter table. |
| `controls.sh` | The small-order controls (orders 5 to 9). |
| `batch.py`, `summarize.py`, `collect_results.py`, `score_windows.py`, `complete_band.py`, `order11.sh`, `run_all.sh` | Drivers of the recorded runs ("waves"), their bookkeeping and the canonical labelling of the hits with nauty `labelg`. `run_all.sh` is the full sequence of waves; it also expects the source files of an earlier revision of this program, which are not in this repository, so it cannot be replayed from this repository alone. |
| `profile_limits.py`, `verify_counts.py` | Read the ranges that the parameter table admits from a lifted table; count all graphs on $n$ vertices by Burnside's lemma. |
| `results/` | `wave_totals.tsv`: per-wave totals of the recorded run (inputs, rejected prefixes, visited nodes, hits, seconds). `hits_n*.tsv`: the 51 graphs found in the six waves that found any, canonical labels with $r$ and $m - r$. `profile_limits.tsv`: the ranges that the parameter table admits at orders 12 to 15, lifted from the order-10 and order-11 tables. `score_windows.tsv`, `burnside.tsv`: two small tables of the recorded run. |

## Build

The scripts write into the current directory and expect the sources in a subdirectory `src/` and nauty in a subdirectory `nauty2_8_9/`, so use an empty work directory. `fetch_nauty.sh` builds `geng` and the object files; the controls also need `labelg`.

```sh
checkers/fetch_nauty.sh                      # downloads nauty 2.8.9 (SHA-256 checked) into checkers/nauty2_8_9
make -C checkers/nauty2_8_9 labelg
cd checkers/residual_second
mkdir -p work && cd work                     # "work/" is ignored by git
mkdir src && cp ../*.py ../*.sh ../*.cpp src/
ln -s ../../nauty2_8_9 nauty2_8_9
bash src/build.sh nauty2_8_9                 # builds ./run, ./residual and ./reference
```

## Small-order controls

```sh
bash src/controls.sh nauty2_8_9
```

For orders 5 to 9 it runs the brute-force reference on every graph and the program on every triangle-free graph, and compares the canonical labels of all graphs with $b > 2r$. It then checks the planted hit, a deeper control at order 9, and that seven residue classes together give the same set as one run. The script prints nothing and exits with status 0 when everything agrees; otherwise it stops with a non-zero status. It takes a few seconds. The files it writes say what was compared:

| File in `logs/controls/` | Expected content |
|---|---|
| `n5.count` to `n9.count` | 1, 3, 19, 113, 1029 (graphs with $b > 2r$, one per isomorphism class, in both programs) |
| `planted.out` | `DUW 0 5` (the five-cycle found when the threshold is lowered) |
| `deep.count` | 10791 (order 9, $r \ge 4$, $m - r \ge 15$, $b > 2r - 4$, both programs) |
| `split.iso` | 1029 lines |

Two further checks without the parameter table, which repeat the re-runs described in the top-level `README.md`:

```sh
unset RESIDUAL_GATE RESIDUAL_MAX_SCORE; export LC_ALL=C
./run 9 0 20 0/1 0 0 0 35 > c9.out 2> c9.log      # stderr ends with inputs=1897 prefix_tests=0 prefix_reject=0 discarded=12 nodes=61233 hits_before_isomorphism=1349
awk '{print $1}' c9.out | nauty2_8_9/labelg -q | sort -u | cmp - logs/controls/n9.brute.iso
for i in 0 1 2 3 4 5; do ./run 10 9 25 $i/6 21 0 0 35; done   # six parts: 11791 inputs in total, 3 hits
```

The three hits at order 10 have the labels of `results/hits_n10.tsv`. `verify.sh` does not run any of this.
