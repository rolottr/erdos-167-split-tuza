# The three DBTL checkers

The three programs decide, for every dense graph $H$ on $k$ vertices, whether $\tau_{\mathrm{bip}}(H) \le 2\nu_3(H)$, and count the graphs where equality holds. Here $\tau_{\mathrm{bip}}(H) = |E(H)| - \mathrm{maxcut}(H)$, $\nu_3(H)$ is the largest number of pairwise edge-disjoint triangles of $H$, and $H$ is dense when $2|E(H)| > \binom{k}{2}$. See the top-level `README.md` for why this is the statement the reduction needs.

The first two programs were written independently, by two different AI model families, from the definitions, and neither author saw the other's code. The third was written by the same model family as the second (Codex), without the first program's C code but with access to its Python reference, its result summary and its Lean bridge, and it was checked against that summary. It is therefore not a blind replication. All three take their graphs from nauty 2.8.9 `geng` (one isomorphism class per graph), so `geng` is shared trusted code. In short: three programs, two model families, one shared dependency. The graph counts, but not the checks, are also confirmed against OEIS (see below).

| Folder | Author | How graphs arrive | Max cut | Packing |
|---|---|---|---|---|
| `graph6_checker/` | Claude Opus 5.5 | graph6 text from `geng` on standard input | Gray-code walk over all $2^{k-1}$ bipartitions | exact branching search for $\lceil \tau_{\mathrm{bip}}/2 \rceil$ triangles, branching on the edge in the fewest live triangles |
| `geng_callback_checker/` | Codex (GPT-6) | compiled into `geng` as its output procedure, no text in between | minimum over all $2^{k-1}$ precomputed monochromatic-pair masks, with a greedy-packing early exit | exact search for $\lfloor \tau_{\mathrm{bip}}/2 \rfloor + 1$ triangles over the triangle list in index order |
| `census_checker/` | Codex (GPT-6), not blind (see above) | C++ callback linked into `geng` | minimum over all $2^{k-1}$ precomputed monochromatic-pair masks | exact $\nu_3$, searching down from a degree-parity upper bound, branching on the lowest remaining edge |

`graph6_checker/dbtl_reference.py` is a third, slow brute force in pure Python, used to cross-check the graph6 checker on all graphs with $k \le 7$.

## Setup

```sh
checkers/fetch_nauty.sh          # downloads nauty 2.8.9 (SHA-256 checked) into checkers/nauty2_8_9 and builds geng
checkers/graph6_checker/build.sh
checkers/geng_callback_checker/build.sh
checkers/census_checker/build.sh   # needs a C++17 compiler
```

`fetch_nauty.sh` downloads `https://pallini.di.uniroma1.it/nauty2_8_9.tar.gz` and checks SHA-256 `c97ab42bf48796a86a598bce3e9269047ca2b32c14fc23e07208a244fe52c4ee`. Set `NAUTY_TARBALL=/path/to/nauty2_8_9.tar.gz` to use a local copy. nauty is not part of this repository and has its own licence.

## Running one order

```sh
checkers/graph6_checker/run_order.sh K [JOBS]
checkers/geng_callback_checker/run_order.sh K [JOBS]
checkers/census_checker/run_order.sh K [JOBS]      # 3 <= K <= 11
```

Each script runs every graph of order `K`, sums the per-class results, compares them with `expected_counts.tsv`, and exits non-zero on any difference. `JOBS` is the number of parallel processes. The graph6 checker also compares the $\tau_{\mathrm{bip}}$ histogram with `expected_tau_hist.txt` and the SHA-256 of each `geng` output stream with `graph6_checker/results/SHA256_geng_streams.txt`. The census checker also compares its whole output, byte for byte, with the recorded run in `census_checker/results/slices.json` (every graph with $2\nu_3 - \tau_{\mathrm{bip}} \le 1$, the counts and two histograms per class).

The graph6 checker reads only the dense graphs (`geng -q K mmin:C`, $C = \binom{K}{2}$, $\mathrm{mmin} = \lfloor C/2 \rfloor + 1$), split into 6 residue classes at $K = 10$ and 32 at $K = 11$, the splits used for the recorded stream checksums. The callback checker generates all graphs for $K \le 10$, so that it also counts them, and only the dense edge range at $K = 11$.

Planted-violation tests: `graph6_checker/controls.sh` and `geng_callback_checker/controls.sh` (described in each folder's README). `verify.sh` runs both, the two witness verifiers, then the three checkers on every $K \le 9$.

Equality witnesses: `census_checker/results/tight_dense_witnesses.json` lists the 52 dense graphs on at most 11 vertices with $\tau_{\mathrm{bip}} = 2\nu_3 > 0$, each with a cut, a packing and a triangle cover. `census_checker/verify_certificates.py` checks the witnesses and recomputes $\tau_{\mathrm{bip}}$, $\nu_3$ and $\tau_3$ from the edges. These are witnesses plus a verifier for the listed equality cases. They are not a certificate of DBTL: that no other graph is an equality case or a violation comes from the enumeration.

## Expected counts

All numbers count isomorphism classes. "Tight" means $\tau_{\mathrm{bip}} = 2\nu_3$. "Tight, zero" are the dense bipartite graphs ($\tau_{\mathrm{bip}} = \nu_3 = 0$).

| $k$ | all graphs | dense graphs | violations | tight, positive | tight, zero | max $\tau_{\mathrm{bip}}$ |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 0 | 0 | 0 | 0 | – |
| 2 | 2 | 1 | 0 | 0 | 1 | 0 |
| 3 | 4 | 2 | 0 | 0 | 1 | 1 |
| 4 | 11 | 4 | 0 | 1 | 1 | 2 |
| 5 | 34 | 14 | 0 | 3 | 1 | 4 |
| 6 | 156 | 78 | 0 | 8 | 3 | 6 |
| 7 | 1,044 | 522 | 0 | 12 | 2 | 9 |
| 8 | 12,346 | 5,350 | 0 | 7 | 3 | 12 |
| 9 | 274,668 | 120,314 | 0 | 6 | 2 | 16 |
| 10 | 12,005,168 | 6,002,584 | 0 | 10 | 6 | 20 |
| 11 | 1,018,997,864 | 509,498,932 | 0 | 5 | 6 | 25 |

Where each number comes from:

- All graphs: graph6 and callback checkers for $k \le 10$ (the census checker counts them for $k \le 7$). At $k = 11$ all three generate only the dense edge range, so "all graphs" there is from OEIS.
- Dense graphs: all three checkers (the census checker from $k = 3$). Every entry of these two columns, $k \le 12$, equals the value computed from OEIS [A000088](https://oeis.org/A000088) (graphs on $k$ vertices) and [A008406](https://oeis.org/A008406) (graphs by number of edges). At $k = 12$ OEIS gives 74,542,499,789 dense graphs.
- Violations and tight, positive: all three checkers, every $k \le 11$ (the census checker from $k = 3$).
- Tight, zero: graph6 and callback checkers. These are the dense bipartite graphs, and the census checker's $\tau_{\mathrm{bip}} = 0$ histogram bin gives the same numbers.
- Max $\tau_{\mathrm{bip}}$: graph6 and census checkers. It equals $\binom{k}{2} - \lfloor k^2/4 \rfloor$, attained by $K_k$, which is an upper bound for every graph on $k$ vertices.

The small-order total used in the graph6 checker's reference comparison is $4 + 11 + 34 + 156 + 1044 = 1{,}249$ graphs ($k = 3, \dots, 7$). An earlier report at the source said 1,248, an arithmetic slip.

Order 11, the correction. The first summary of the graph6 checker's order-11 run printed `tight=0 tight_nonzero=0` for every slice. That run was made without the flag `-t`, so the tight fields were not computed, and the summary is not shipped here. The source commit pinned for the first implementation (`7f3ba91`, see `graph6_checker/README.md`) carries the correction: 11 equality cases at order 11, 5 of them with $\nu_3 > 0$, from a rerun of its 128-bit variant `dbtl_check12.c -t -x`. For this release the shipped `dbtl_check.c` was also rerun with `-t` (`graph6_checker/results/order11_rerun.txt`) and gives the same 11 and 5. The callback and census checkers find the same numbers, and the five positive cases are the same five isomorphism classes in all three programs (compared with nauty `labelg`). All five have $\tau_{\mathrm{bip}} = 8$ and $\nu_3 = 4$. This does not affect the theorem, which needs only the violation count.

## Run times

Measured for this release. Laptop: Apple Silicon Mac, Apple clang. Server: Linux x86-64, gcc, shared with other jobs (load average about 19 on 24 cores during the order-11 runs, so these times are pessimistic). The order-11 runs were made on the server only.

| $k$ | graph6 checker | callback checker | census checker |
|---:|---|---|---|
| $\le 9$ | under 1 s per order | under 1 s per order | under 1 s per order |
| 10 | 2.4 s wall with 4 jobs on the laptop (about 9 s of CPU) | 1 s wall with 4 jobs on the laptop (about 2.5 s of CPU) | 1 s wall with 4 jobs on the laptop (about 3.6 s of CPU) |
| 11 | 445 s wall, 4 processes, plain pipeline with `-t`; 867 s through `run_order.sh` (with stream checksums) | 65 s wall through `run_order.sh`, 4 classes | 552 s wall through `run_order.sh`, 32 classes 4 at a time |

The rerun of the graph6 checker at order 11 is in `graph6_checker/results/order11_rerun.txt`. The callback checker's original order-11 outputs are in `geng_callback_checker/results/`, the census checker's in `census_checker/results/slices.json`.

## The two residual checkers

`residual_first/` and `residual_second/` are two further programs, written by Codex (GPT-6) agents, for the residual statement R($n$) at orders 10 to 15 (see the top-level `README.md`, section "Orders 13, 14 and 15 by computation"). They are separate from the three-program check above and `verify.sh` does not run them. Each has its own README with build instructions and a small-order control.
