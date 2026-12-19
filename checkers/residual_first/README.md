# Residual statement at orders 12 to 15: first program

This is the first of two programs that checked the residual statement R($n$) for $n = 13$, 14 and 15:

> for every graph $J$ on $n$ vertices, with $m = |E(J)|$, $r = \nu_3(J)$ the largest number of pairwise edge-disjoint triangles and $b$ the least number of edges whose deletion leaves a bipartite graph, if $2(m - r) > \binom{n}{2}$ then $b \le 2r$.

The residual statement is the hypothesis of the Lean theorem `split_graph_tuza_of_residual` (`Erdos167Split/ResidualReduction.lean`). The top-level `README.md`, section "Orders 13, 14 and 15 by computation", says what the two programs found, what they share and what was re-run. The program is not certified in Lean.

## What it is

| File | Content |
|---|---|
| `residual_stability_census.cpp` | The enumerator. It is linked into nauty 2.8.9 `geng` as its prune, pre-prune and output callbacks and enumerates all graphs on $n$ vertices, as their complements, by canonical augmentation. It prunes with bounds on the edges, cuts and triangle packings that a descendant can have. It prints every graph with $b > 2r$ and $m - r$ at least $\lfloor (n-1)^2/4 \rfloor$ as one line `graph6 n m b r deficit`. Options are read from environment variables named `A167_*` (see `main` at the end of the file): `A167_WEAK_ONLY` searches for violations of R($n$) only, `A167_MIN_R` and `A167_MAX_R` restrict the packing number, and the others switch individual pruning rules on or off. |
| `split15_replay.py` | The driver of the runs at orders 12 to 15: the complete census at 12 and 13 (compared with the list below), then at 14 and 15 one search for each range of the packing number. It stops on any output that is a counterexample to R($n$) or differs from the stored list. |
| `residual_near_extremals.txt` | The 90 graphs the census found at orders 9 to 13 (12, 25, 15, 21, 17): `graph6 n m b r deficit`, then the distance to the nearest five-cycle blow-up and its description. The labels at orders 9 to 11 are those of an earlier run and are not the labels the census prints; the graphs are the same up to isomorphism. |
| `residual_restricted_shards.tsv` | Per-shard counts of the searches at $r = 3$ and $r \ge 4$ for orders 14 to 18 (visited and surviving partial graphs at each level). The driver reads the residues and the packing ranges of the order-14 and order-15 searches from it. |
| `build.sh`, `controls.sh` | Added for this release. |

The argument for the pruning rules is in the author's notes, which are not part of this repository. The other program (`../residual_second/`) is separate code. A third session compared the two programs: their graph lists agree graph by graph at orders 10 to 13 and they agree on the absence of violations at 14 and 15. That session did not examine the pruning of this program.

## Build

```sh
checkers/fetch_nauty.sh                      # downloads nauty 2.8.9 (SHA-256 checked) into checkers/nauty2_8_9
checkers/residual_first/build.sh              # needs a C and a C++17 compiler; builds ./check
```

## Small-order control

```sh
checkers/residual_first/controls.sh
```

The census runs at orders 9 and 10, in four residue classes each. Its output must be, up to isomorphism (canonical labels from nauty `labelg`), exactly the rows of `residual_near_extremals.txt` of that order with the same $m$, $b$ and $r$, and no listed graph may violate R($n$). Expected output:

```
residual census order 9: graphs=12 hits=12 residual_violations=0, same graphs and values as residual_near_extremals.txt up to isomorphism -> OK
residual census order 10: graphs=25 hits=25 residual_violations=0, same graphs and values as residual_near_extremals.txt up to isomorphism -> OK
residual census controls OK
```

It takes under a second on a laptop. The script exits non-zero on any difference. `verify.sh` does not run it.

## The full replay

`split15_replay.py` replays orders 12 to 15. It was not run for the release 1.5.0. It was run after the tag, on 18 December 2026, from the tagged sources on a Linux machine with `--jobs 10`: the stored lists at orders 12 and 13 were reproduced and no violation was found at orders 14 and 15 (wall times 5 s, 104 s, about 10 minutes and about 36 minutes).

```sh
out=$(mktemp -d)
python3 -B checkers/residual_first/split15_replay.py checkers/residual_first/check "$out/results" --jobs 4
```

The author's recorded wall times are 5 s at order 12, 102 s at 13, 31 minutes at 14 and 27 minutes at 15, the last two with several workers.

## Traversal counts in CI

The [CI replay](../replay_11_15.py) uses the same batches as the standalone driver. It also checks the visited and surviving partial graphs at each level from 9 through the target order against `residual_restricted_shards.tsv`. A traversal count depends on which partial graphs the program prunes. Two searches can test the same statement and visit different numbers of partial graphs.

The manifest records bounds, residues, parent caching and inheritance, but omits some pruning options. We reconstructed the following settings using the unchanged checker on short prefixes of the search. CI requires the full counts to match, including deeper levels. The original searches still run with their original settings.

| Manifest rows | Commands for comparison with the manifest, from this directory |
|---|---|
| Strong, $r=3$, orders 14 and 15 | For each order `n`, run `A167_MIN_R=3 A167_MAX_R=3 A167_STRONG_FAIL_ONLY=1 A167_DEGREE_AVERAGE=1 ./check -q "$n"`. The standalone driver omits the degree-average bound. |
| Weak, $r\ge 4$, order 14 | For each `i` from 0 through 3, run `A167_WEAK_ONLY=1 A167_MIN_R=4 A167_PARTIAL_BUDGET=200 ./check -q 14 "$i/4"`. The standalone driver uses a budget of 100 and several additional bounds. |
| Weak, $r\ge 4$, order 15 | Use the driver's 128 classes directly. Classes 0–24 run without parent caching and 25–127 enable it. The default cache starts at level 12, after the initial split at level 11. |

Start with no `A167_*` environment variables. The first two rows add six runs. For example, with $r=3$ at order 14 the default driver visits 70,656 graphs at level 9 and retains 6,583. Enabling the degree-average bound gives the manifest's 13,795 visits and 247 survivors. Both orders matched the $r=3$ rows through level 12 in the prefix test. At order 14 with $r\ge4$, all four classes matched through level 10 with the options above. The budget limits the search for a packing witness at internal nodes only.

CI prints each shard's command, exit status, level counts and output before validating them. A missing level means zero visits. The totals sum callback invocations, including repeated ancestors before the split. The low-packing runs have no corresponding manifest rows. Every run at orders 14 and 15 must finish with zero hits.
