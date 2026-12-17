# Tuza's conjecture for split graphs with clique part of size at most 11

Version 1.0.0. A computer-assisted partial result on Erdős Problem #167 (Tuza's conjecture): the inequality $\tau_3(G) \le 2\nu_3(G)$ holds for every finite split graph $G$ whose vertex set splits into a clique $K$ with $|K| \le 11$ and an independent set (in particular for every split graph of clique number at most 11), by a Lean-verified reduction to a property of dense graphs on at most 11 vertices that was checked exhaustively by three computer programs from two AI model families.

Only the reduction, and the case $|K| \le 6$, are checked by Lean 4 (`v4.34.1`, Mathlib `v4.34.1`). The dense-graph property for orders 7 to 11, the transfer from one graph per isomorphism class to all graphs, and the trust in nauty `geng` and in the C and C++ checkers are not formally verified. That part rests on the agreement of the three programs, which share `geng` as a dependency.

Tuza's conjecture is open. This repository does not prove it in general, and it does not prove it for all split graphs. Section [What is not claimed](#what-is-not-claimed) lists the limits.

## The problem

For a finite simple graph $G$, let $\nu_3(G)$ be the largest number of pairwise edge-disjoint triangles in $G$, and let $\tau_3(G)$ be the smallest number of edges whose deletion leaves no triangle. Tuza's conjecture states that $\tau_3(G) \le 2\nu_3(G)$ for every graph $G$. Erdős listed it as Problem #167: if $G$ has at most $k$ edge-disjoint triangles, can $G$ be made triangle-free by removing at most $2k$ edges ([erdosproblems.com/167](https://www.erdosproblems.com/167))? The bound $3\nu_3$ is trivial, and $K_4$ shows that the factor 2 cannot be lowered.

A graph is a split graph if its vertex set is the disjoint union of a clique $K$ and an independent set $I$. Split graphs are chordal. Tuza's conjecture is still open for split graphs in general (see [Prior work](#prior-work)).

## The theorem

> Theorem (computer-assisted). Let $G$ be a finite graph with a split partition $V(G) = K \cup I$, where $K$ is a clique with $|K| \le 11$ and $I$ is an independent set of any size. Then $\tau_3(G) \le 2\nu_3(G)$.

> Corollary. Every split graph of clique number at most 11 satisfies $\tau_3(G) \le 2\nu_3(G)$.

The corollary holds because every split graph has a split partition in which $K$ is a maximum clique (if a vertex of $I$ is adjacent to all of $K$, move it into $K$). The class of the theorem contains some split graphs of clique number 12 (those with $|K| = 11$ and a vertex of $I$ adjacent to all of $K$), but not all of them.

## DBTL and "dense"

For a finite graph $H$ on $n$ vertices:

- $H$ is dense if $2|E(H)| > \binom{n}{2}$, that is, if $H$ has more than half of all possible edges.
- $\tau_{\mathrm{bip}}(H) = |E(H)| - \mathrm{maxcut}(H)$ is the smallest number of edges whose deletion makes $H$ bipartite. Equivalently, it is the minimum over all vertex sets $A$ of the number of edges with both ends in $A$ or both ends outside $A$ (the monochromatic edges of the cut $(A, A^c)$).

> DBTL($n$) (dense bipartite-Tuza lemma). Every dense graph $H$ on $n$ vertices satisfies $\tau_{\mathrm{bip}}(H) \le 2\nu_3(H)$.

In Lean, `SatisfiesDBTL H` says: there are a vertex set `A` and an edge-disjoint triangle packing `P` of `H` such that at most `2 * P.card` edges of `H` are monochromatic for `(A, Aᶜ)`. Minimising over `A` and maximising over `P` independently shows that this is the inequality above. The density condition is the strict inequality `K.card.choose 2 < 2 * H.edgeFinset.card`.

Since a bipartite graph has no triangle, $\tau_3(H) \le \tau_{\mathrm{bip}}(H)$, so DBTL($n$) implies Tuza's inequality for every dense graph on $n$ vertices. We make no novelty claim for that consequence.

## Why DBTL on at most 11 vertices gives the theorem for any independent part

Lean proves (theorem `split_graph_tuza_of_dbtl`): if every dense graph on the vertex set $K$ satisfies DBTL, then $G$ satisfies Tuza's inequality. The size of $I$ never enters the DBTL hypothesis. The written argument follows. It is the argument of the Lean proof, and it was re-derived by hand by two independent reviewers (see [Provenance](#provenance-and-ai-assistance)).

Let $k \ge \nu_3(G)$. Since $I$ is independent, every triangle of $G$ either lies inside $K$, or is $\{w, u, v\}$ with $w \in I$ and $u, v \in N(w) \cap K$ (a cross triangle).

1. For each $w \in I$ choose a matching $f_w$ among the pairs of $N(w) \cap K$, such that the sets $f_w$ are pairwise disjoint, and with $s = \sum_w |f_w|$ as large as possible. The triangles $\{w, u, v\}$ with $uv \in f_w$ form an edge-disjoint packing $P_{\mathrm{out}}$ of size $s$. Let $M = \bigcup_w f_w$, a set of $s$ edges inside $K$.
2. If $2s \ge \binom{|K|}{2}$, delete all edges inside $K$. That is at most $2s \le 2k$ edges, and every triangle has an edge inside $K$, so none survives.
3. Otherwise let $H$ be the graph on $K$ with edge set (all pairs of $K$) minus $M$. It has $\binom{|K|}{2} - s > \binom{|K|}{2}/2$ edges, so it is dense. DBTL gives a set $A \subseteq K$ and a packing $P_{\mathrm{in}}$ of triangles of $H$ such that at most $2|P_{\mathrm{in}}|$ edges of $H$ are monochromatic for $A$. A triangle of $P_{\mathrm{in}}$ and a triangle $\{w, u, v\}$ of $P_{\mathrm{out}}$ share at most one vertex, because sharing $u$ and $v$ would put $uv \in M$ into $H$. So $P_{\mathrm{out}} \cup P_{\mathrm{in}}$ is a packing of $G$, and $s + |P_{\mathrm{in}}| \le k$. Delete $M$ and the monochromatic edges of $H$. The remaining edges inside $K$ all cross $(A, K \setminus A)$, so no triangle inside $K$ survives.
4. For $w \in I$, the remaining edges inside $N(w) \cap K$ form a bipartite graph $B_w$. A matching of $B_w$ larger than $f_w$ could replace $f_w$ (its edges are not in $M$, so it stays disjoint from every other $f_{w'}$) and would increase $s$. So the matching number of $B_w$ is at most $|f_w|$, and by König's theorem $B_w$ has a vertex cover $U_w$ with $|U_w| \le |f_w|$. Delete the edges $wu$ for $u \in U_w$. A surviving cross triangle $\{w, u, v\}$ would need $uv \in B_w$ with $u, v \notin U_w$, which is impossible.
5. In total at most $s + 2|P_{\mathrm{in}}| + \sum_w |f_w| = 2(s + |P_{\mathrm{in}}|) \le 2k$ edges were deleted.

So DBTL($|K|$) for all dense graphs on the vertex set $K$ suffices. DBTL is invariant under graph isomorphism (an isomorphism carries a cut to a cut and a packing to a packing), so it is enough to check one graph from each isomorphism class of dense graphs on $|K|$ vertices. That is what the three programs do for every $|K| \le 11$: 509,498,932 classes at $|K| = 11$, with no violation. This last step (isomorphism invariance and the completeness of the enumeration) is not formalised in Lean.

Within this proof strategy every dense graph on $K$ is needed: for any edge set $M$ with $|M| < \binom{|K|}{2}/2$, giving each $uv \in M$ its own vertex of $I$ adjacent to $u$ and $v$ makes $M$ the set of step 1.

## Evidence classes

| Claim | Evidence | Where |
|---|---|---|
| Reduction: DBTL on all dense graphs on $K$ implies Tuza's inequality for $G$ (`split_graph_tuza_of_dbtl`) | Lean kernel proof, axioms `propext`, `Classical.choice`, `Quot.sound` only | `Erdos167Split/Reduction.lean` |
| The reduction stated with the Tuza statement's own definitions (`split_graph_tuza_of_dbtl_spec`) | Lean kernel proof, same axioms. The definitions in `Erdos167Split/Definitions.lean` were compared line by line with formal-conjectures (see below) | `Erdos167Split/Statement.lean`, `Erdos167Split/Definitions.lean` |
| DBTL for every dense graph on at most 6 vertices, hence the theorem for $\lvert K \rvert \le 6$ (`dbtl_of_card_le_six`, `erdos_167_split_card_le_six`) | Lean kernel proof without enumeration, same axioms. Already implied mathematically by the treewidth result of Botler, Fernandes and Gutiérrez | `Erdos167Split/Reduction.lean` |
| DBTL($n$) for every $n \le 11$ (0 violations among 509,498,932 dense graphs at $n = 11$) | Exhaustive computation by three programs from two model families (one Claude, two Codex), all three using nauty `geng`. Not certified in Lean | `checkers/` |
| Graph counts: all graphs and dense graphs for each $n \le 11$ | The three programs, and equal to the values computed from OEIS A000088 and A008406 | `checkers/README.md` |
| The 52 dense graphs with $\tau_{\mathrm{bip}} = 2\nu_3 > 0$ on at most 11 vertices are equality cases | Recorded witnesses (cut, packing, cover) plus a Python verifier that recomputes the optima. This checks the listed graphs only. That the list is complete, and that DBTL holds for the other graphs, comes from the enumeration | `checkers/census_checker/` |
| DBTL($n$) for every graph on $\lvert K \rvert$ vertices follows from DBTL for one graph per isomorphism class | Paper argument (above), not in Lean | this file, the note |
| The theorem for $\lvert K \rvert \le 11$ | Lean reduction plus the computation plus the paper step above | |

The trusted base of the computation is nauty 2.8.9 `geng` (as the generator of isomorphism classes), the C and C++ compilers, and the checkers. The three programs are:

1. `checkers/graph6_checker/`, written by Claude Opus 5.5 from the definitions.
2. `checkers/geng_callback_checker/`, written by Codex (GPT-6) from the definitions, without access to the first program's code.
3. `checkers/census_checker/`, written by Codex (GPT-6) without the first program's C code but with access to its Python reference, its result summary and its Lean bridge, and checked against that summary. It is not a blind replication, and it comes from the same model family as the second program.

So the computation is backed by three programs, two model families and one shared dependency (`geng`). The first two programs pass planted-violation tests, and the first agrees graph by graph with a slow Python brute force on all 1,249 graphs with 3 to 7 vertices. The third reproduces its recorded outputs byte for byte.

## Counts

Counts of isomorphism classes, from all three programs unless stated otherwise. The third program does not run orders 1 and 2, and none of the three counts all graphs at order 11. Details, the source of each number and run times are in [`checkers/README.md`](checkers/README.md).

| $n$ | all graphs | dense graphs | DBTL violations | equality cases $\tau_{\mathrm{bip}} = 2\nu_3 > 0$ | equality cases $\tau_{\mathrm{bip}} = \nu_3 = 0$ |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 0 | 0 | 0 | 0 |
| 2 | 2 | 1 | 0 | 0 | 1 |
| 3 | 4 | 2 | 0 | 0 | 1 |
| 4 | 11 | 4 | 0 | 1 | 1 |
| 5 | 34 | 14 | 0 | 3 | 1 |
| 6 | 156 | 78 | 0 | 8 | 3 |
| 7 | 1,044 | 522 | 0 | 12 | 2 |
| 8 | 12,346 | 5,350 | 0 | 7 | 3 |
| 9 | 274,668 | 120,314 | 0 | 6 | 2 |
| 10 | 12,005,168 | 6,002,584 | 0 | 10 | 6 |
| 11 | 1,018,997,864 (OEIS) | 509,498,932 | 0 | 5 | 6 |

At $n = 11$ the programs enumerate only the dense edge range, so the total number of graphs there is the OEIS value. An earlier summary of the first program printed `tight=0` for every order-11 slice. That run had been made without the option `-t` that computes equality cases, so those fields were not counts. The first program, rerun with `-t`, finds 11 equality cases at $n = 11$, 5 of them with $\nu_3 > 0$, as do the other two programs, and the 5 positive cases are the same 5 isomorphism classes in all three (checked with nauty `labelg`). All five have $\tau_{\mathrm{bip}} = 8$ and $\nu_3 = 4$. The equality counts do not affect the theorem, which needs only the violation count.

## What is not claimed

- Tuza's conjecture in general. It is open.
- Tuza's conjecture for split graphs whose clique part has 12 or more vertices (except those that also have a split partition with at most 11 clique vertices). A check of DBTL(12) is running and is not part of this version.
- A Lean certificate of the enumeration. Lean checks the reduction only. The step from the computation to the Lean hypothesis (isomorphism invariance and completeness of `geng`) is a paper argument.
- An independent check of orders 9 to 11 by a program that does not use `geng`. The validation of this release ran its own generator-free checker only up to order 8. For orders 9 to 11 the evidence is the agreement of the three programs, which all use `geng`, together with the agreement of their graph counts with OEIS.
- That the reduction method is new. Zeng's preprint (below) has a maximum-cut criterion, and Traverso Gianini's work a "residual cut implication", that may be related. We have not read either in full. Uyar's deposit (below) uses König duality for split graphs in a similar way.
- Priority for $|K| \le 8$. Uyar reported that range earlier, in Lean (see below).
- That DBTL holds for every $n$, or that DBTL is necessary for split-graph Tuza. DBTL($n$) for all $n$ would imply Tuza's conjecture for every graph with more than half of all possible edges.
- Novelty of the case $|K| \le 6$, which follows from the result of Botler, Fernandes and Gutiérrez. It is new only as a Lean proof.

## Prior work

These are the earlier results we found on Tuza's conjecture for split graphs and closely related classes, checked on 17 December 2026. This is not a complete literature search. As far as we found on 17 December 2026, the statement of the theorem is new for split partitions with $9 \le |K| \le 11$. For $|K| \le 8$ the result was reported earlier by Uyar (Zenodo, not peer reviewed), and our computation gives an independent confirmation of that range by a different method. Botler, Fernandes and Gutiérrez (2021) covers clique number at most 7. A literature search cannot prove that no earlier result exists. We do not claim that the reduction method is new.

- F. Botler, C. G. Fernandes and J. Gutiérrez, *On Tuza's conjecture for triangulations and graphs with small treewidth*, Discrete Mathematics 344(4) (2021), 112281, [doi:10.1016/j.disc.2020.112281](https://doi.org/10.1016/j.disc.2020.112281), [arXiv:2002.07925](https://arxiv.org/abs/2002.07925). Proves the conjecture for graphs of treewidth at most 6, which implies it for every $K_8$-free chordal graph. Split graphs are chordal, so this covers every split graph with clique number at most 7, in particular every split graph with $|K| \le 6$.
- M. Bonamy, Ł. Bożyk, A. Grzesik, M. Hatzel, T. Masařík, J. Novotná and K. Okrasa, *Tuza's conjecture for threshold graphs*, Discrete Mathematics & Theoretical Computer Science 24(1) (2022), [arXiv:2105.09871](https://arxiv.org/abs/2105.09871). Proves the conjecture for threshold graphs (graphs that are both split graphs and cographs), of any size.
- L. Chahua and J. Gutiérrez, *On Tuza's conjecture in dense graphs*, Discrete Applied Mathematics 377 (2025), 225–233, [doi:10.1016/j.dam.2025.06.049](https://doi.org/10.1016/j.dam.2025.06.049), [arXiv:2405.11409](https://arxiv.org/abs/2405.11409). Proves the conjecture for split graphs on $n$ vertices with minimum degree at least $3n/5$.
- L. Chahua and J. Gutiérrez, *On Tuza's conjecture in co-chain graphs*, [arXiv:2211.07766](https://arxiv.org/abs/2211.07766). States that the conjecture remains open for split graphs and interval graphs.
- A. Uyar, *Tuza's conjecture for all $K_9$-free split graphs, exact König kernelization, and all-order degree-three split graphs in Lean 4*, Zenodo preprint, 3 December 2026 (revised December 2026), [zenodo.org/records/24765086](https://zenodo.org/records/24765086), [doi:10.5281/zenodo.24765086](https://doi.org/10.5281/zenodo.24765086), code at [github.com/aliuyar1234/verified-combinatorics](https://github.com/aliuyar1234/verified-combinatorics/tree/main/38-tuza-split-graphs). Not peer reviewed. It reports a Lean 4 proof (Lean core library only) that every split graph with a specified clique part of size at most 8 satisfies Tuza's inequality, with any neighbourhood types and multiplicities, hence every $K_9$-free split graph. The case $|K| = 8$ is computer-assisted: a Python program generated a pattern-forcing certificate that the Lean kernel checks. It also proves an exact kernelization of split graphs by König duality, a reduction of the same kind as Step 4 of our argument, and it shows that covers built from a bipartition of $K$ alone can fail at $|K| = 8$. That obstruction concerns a different strategy: our reduction first removes the bases $M$ of a maximum cross packing (Step 1) and only then uses a cut. We have not judged the correctness of this deposit.
- Z. Zeng, *Tuza's conjecture for split graphs with an eight-vertex clique part and two neighborhood types*, Preprints.org, August 2026, [preprints.org/manuscript/202608.1304](https://www.preprints.org/manuscript/202608.1304), [doi:10.20944/preprints202608.1304.v1](https://doi.org/10.20944/preprints202608.1304.v1). Not peer reviewed. By its abstract (read through the Crossref record, since the page refused automated access), it proves the conjecture for split graphs with $|K| = 8$ whose triangle-active vertices of $I$ have at most two distinct neighbourhoods in $K$, with any multiplicities, and gives a "maximum-cut criterion" that settles part of the $|K| = 8$ case. We could not access the full text, and that criterion may be related to the reduction used here. Our theorem contains the statement of this result.
- Y. Huang et al., *Épi: Towards a persistent, self-improving agent for autonomous research*, October 2026, [arXiv:2610.24944](https://arxiv.org/abs/2610.24944). A technical report, not peer reviewed, that includes a computer-assisted proof for split graphs with $|K| = 8$ and at most three triangle-active neighbourhood types, with any multiplicities. Our theorem contains the statement of this result.
- MathIsEvenEasier, *Tuza's conjecture for split graphs with two neighborhood types*, October 2026, [github.com/MathIsEvenEasier/tuza-two-types](https://github.com/MathIsEvenEasier/tuza-two-types/tree/27fa3a67f22a05a9fa6bc8cb7ae2604c9323a58b). A Lean proof, not independently reviewed, for split graphs of any clique size whose vertices of $I$ with at least two neighbours in $K$ have at most two distinct neighbourhoods.
- J. P. Traverso Gianini, *Tuza's conjecture for split graphs with a sufficiently large clique part*, Palomar Registry, December 2026, [PALOMAR-2026-12-04-000062](https://data.palomar-registry.org/entries/PALOMAR-2026-12-04-000062-v1.json). A Lean formalisation for split graphs whose clique part is larger than a tower-type bound (a tower of height 58), with any independent side. It does not overlap with $|K| \le 11$.
- E. W. Weisstein (ed.), *Tuza's conjecture*, MathWorld, updated 16 December 2026, [mathworld.wolfram.com/TuzasConjecture.html](https://mathworld.wolfram.com/TuzasConjecture.html). A survey page that lists the split-graph results above and states that they do not settle all split graphs.

Results on other classes, none of which contains the split graphs with $|K| \le 11$ (a split graph with small $K$ can have unbounded degree and few edges relative to its order). All are 2026 preprints, not peer reviewed as far as we know:

- Z. Liu and Q. Zeng, *Tuza's conjecture under an edge-count condition*, [arXiv:2610.15539](https://arxiv.org/abs/2610.15539): every sufficiently large $n$-vertex graph with at least $n^2/4 - cn$ edges, for each fixed $c < 2$.
- A. Gupta, *Tuza's conjecture for graphs of maximum degree at most seven*, [arXiv:2608.06538](https://arxiv.org/abs/2608.06538).
- A. Kandasamy, *Tuza's conjecture for graphs of maximum degree at most 10*, [arXiv:2610.15269](https://arxiv.org/abs/2610.15269).
- Y. Tsujimura, *Triangle-overlap cores and density bounds for Tuza's conjecture*, [arXiv:2611.11128](https://arxiv.org/abs/2611.11128): conditions on the number of triangles per edge and on the average degree.
- Y. Chen and Z. Hu, *On Tuza's conjecture for complete 4-partite graphs*, [arXiv:2612.26692](https://arxiv.org/abs/2612.26692).
- S. Wang, *A bound below 2.8 for Tuza's conjecture*, [arXiv:2609.13831](https://arxiv.org/abs/2609.13831): $\tau_3 \le (165/59)\nu_3$ for every graph.

The Lean statement of Tuza's conjecture follows [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures): `SimpleGraph.IsTrianglePacking`, `SimpleGraph.CanBeMadeTriangleFree` and the statement of `Erdos167.erdos_167` in `Erdos167Split/Definitions.lean` have the same text as [`FormalConjectures/ErdosProblems/167.lean`](https://github.com/google-deepmind/formal-conjectures/blob/394fe6236e0e054ec805ded296291503484045c5/FormalConjectures/ErdosProblems/167.lean) and [`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique.lean`](https://github.com/google-deepmind/formal-conjectures/blob/394fe6236e0e054ec805ded296291503484045c5/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique.lean) at commit `394fe62` (17 December 2026). This was checked by comparing the text, not by a Lean proof: this repository depends on Mathlib only.

## Lean theorems

All names are in namespace `Erdos167.SplitTuza` unless stated. Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound` (checked by `Audit.lean`).

| Lean name | Statement |
|---|---|
| `split_graph_tuza_of_dbtl` | If `G` has clique `K` and independent complement, and every graph `H` on `↥K` with `K.card.choose 2 < 2 * H.edgeFinset.card` satisfies `SatisfiesDBTL H`, then for every `k`, `(∀ T, IsTrianglePacking G T → T.card ≤ k) → CanBeMadeTriangleFree G (2 * k)` |
| `split_graph_tuza_of_dbtl_spec` | The same, with `SimpleGraph.IsTrianglePacking` and `SimpleGraph.CanBeMadeTriangleFree` from `Erdos167Split/Definitions.lean` |
| `isTrianglePacking_eq_spec`, `canBeMadeTriangleFree_eq_spec`, `isSplitGraph_eq_spec` | The predicates of the reduction file are equal (by `rfl`) to those of the definitions file |
| `bipartite_konig_cover_and_matching` | König's theorem for bipartite graphs, via Hall's theorem |
| `four_mul_edges_le_of_cliqueFree_three_not_bipartite` | A triangle-free, non-bipartite graph on $n$ vertices has $4|E| \le (n-1)^2 + 4$ |
| `dbtl_of_nu_zero` | A dense triangle-free graph satisfies DBTL |
| `dbtl_of_card_le_six` | DBTL for every dense graph on at most 6 vertices |
| `erdos_167_split_card_le_six`, `erdos_167_split_card_le_six_spec` | Tuza's inequality for every split graph with $\lvert K \rvert \le 6$ |

`Erdos167Split/Reduction.lean` is the development file `Erdos167DBTLPrep.lean` with the namespace `Erdos167.DBTLPrep` renamed to `Erdos167.SplitTuza` and some documentation comments rewritten. After removing comments, the two files differ only in the `namespace` and `end` lines. `Erdos167Split/Definitions.lean` is unchanged from the development file `Erdos167Def.lean`.

## Repository layout

| Path | Content |
|---|---|
| `Erdos167Split.lean` | Root module |
| `Erdos167Split/Definitions.lean` | Statement of Tuza's conjecture and its definitions (text as in formal-conjectures), with basic lemmas |
| `Erdos167Split/Reduction.lean` | König's theorem, the reduction, DBTL for at most 6 vertices |
| `Erdos167Split/Statement.lean` | The reduction restated with the definitions of `Definitions.lean` |
| `Audit.lean` | `#print axioms` for the public theorems |
| `checkers/` | The three DBTL checkers, their tests, expected counts, recorded outputs and equality witnesses (see `checkers/README.md`) |
| `paper/` | Short note with the theorem, the proof of the reduction and the computation |
| `verify.sh` | End-to-end check |

## How to verify

Requirements: [elan](https://lean-lang.org/install/) (it installs Lean `v4.34.1` from `lean-toolchain`), `git`, `curl`, `make`, a C compiler (`cc`), a C++17 compiler (`c++`), `python3` (3.9 or later) and Python 3.10 or later (as `python3` or `python3.1x`, needed by `verify_tight.py`).

```sh
git clone https://github.com/rolottr/erdos-167-split-tuza.git
cd erdos-167-split-tuza
lake exe cache get   # download the prebuilt Mathlib for the pinned version
./verify.sh
```

`verify.sh` runs `lake exe cache get` itself when Mathlib is missing. It then:

1. scans the Lean sources for `sorry`, `admit`, `native_decide`, `unsafe`, `axiom` declarations, `implemented_by` and `extern`, outside comments,
2. runs `lake build` and fails on any error or warning,
3. runs `lake env lean Audit.lean` and fails unless every listed theorem uses only `propext`, `Classical.choice` and `Quot.sound`,
4. downloads nauty 2.8.9 (checking its SHA-256) and builds `geng` and the three checkers,
5. runs the planted-violation tests of the first two checkers, checks the SHA-256 sums of the third checker's recorded files, and runs the two Python verifiers of the recorded equality witnesses,
6. runs the three checkers on every order $n \le 9$ (the third from $n = 3$) and compares the counts with `checkers/expected_counts.tsv` (for the first checker also the $\tau_{\mathrm{bip}}$ histogram and the SHA-256 of each `geng` stream, for the third its recorded output, byte for byte),
7. checks that the note is present,

and prints `VERIFY_OK` as its last line when everything passes. With Mathlib already downloaded, a run takes about a minute on a laptop, most of it the Lean build.

Orders 10 and 11 are separate commands (after `./verify.sh` or `checkers/fetch_nauty.sh`). The last argument is the number of parallel processes.

```sh
checkers/geng_callback_checker/run_order.sh 10 4   # about 1 s on a laptop
checkers/graph6_checker/run_order.sh 10 4          # about 3 s on a laptop
checkers/geng_callback_checker/run_order.sh 11 4   # about 1 minute on 4 cores of a shared server
checkers/graph6_checker/run_order.sh 11 4          # about 15 minutes on 4 cores of a shared server
checkers/census_checker/run_order.sh 10 4          # about 1 s on a laptop
checkers/census_checker/run_order.sh 11 4          # about 9 minutes on 4 cores of a shared server
```

Each prints its counts and ends in `OK`, or `MISMATCH` with a non-zero exit status.

To rebuild the note: `tectonic paper/split_tuza_note.tex`.

## Provenance and AI assistance

Authored and maintained by Nicolas Fernando Martini (nmartini.dev@gmail.com). The mathematics, the Lean proofs, the checkers and the note were produced with AI assistance:

- The Lean files (the reduction, König's theorem, the case of at most 6 vertices, the definitions) were written by AI agents of a multi-agent setup using Gemini and Codex models. The development history does not record which model wrote which part.
- The first checker (`checkers/graph6_checker/`) and an independent audit of the reduction, including a hand re-derivation and a Lean check against the specification definitions, were done by Claude Opus 5.5.
- The second checker (`checkers/geng_callback_checker/`) and a second independent re-derivation of the reduction were done by Codex (GPT-6), without access to the first checker's code.
- The third checker (`checkers/census_checker/`), the equality witnesses and a cross-check of the first checker's counts were done by Codex (GPT-6), with access to the first checker's Python reference, summary and Lean bridge.
- Claude Opus 5.5 assembled this repository, wrote the restatement file `Erdos167Split/Statement.lean`, the scripts around the checkers, `checkers/census_checker/verify_certificates.py` and the note, and reran the first checker at order 11.

The Lean results are checked by the Lean kernel with standard axioms only. The computation is checked by three programs, not by Lean. No independent human review is recorded. Before publication a separate Claude Opus 5.5 session validated the release: it read the code of the three checkers against the Lean statement (without running them), re-derived the reduction and the isomorphism step, recomputed DBTL up to order 8 with its own program without `geng`, and checked the prior work. It found no mathematical error and asked for wording fixes, which are applied here.

## Citation

See `CITATION.cff`.

## License

Copyright 2026 Nicolas Fernando Martini. Licensed under the [Apache License, Version 2.0](LICENSE).
