# Tuza's conjecture for split graphs with clique part of size at most 11

**Version 1.4.0.** Preliminary, statements checked separately, wording review may follow: the block gluing and the six further criteria added in this version. The additions of versions 1.1.0 to 1.3.0 were checked in separate sessions before their release (1.3.0: a separate session of Claude Opus 5.5); see [Provenance](#provenance-and-ai-assistance).

Correction of 17 December 2026: prior-work section updated after an audit of outside claims. No theorem changed. That correction is not in the tagged version 1.3.0, whose tag stays on the commit before it; version 1.4.0 contains it.

A computer-assisted partial result on Erdős Problem #167 (Tuza's conjecture): the inequality $\tau_3(G) \le 2\nu_3(G)$ holds for every finite split graph $G$ whose vertex set splits into a clique $K$ with $|K| \le 11$ and an independent set (in particular for every split graph of clique number at most 11), by a Lean-verified reduction to a property of dense graphs on at most 11 vertices. Lean 4 and Mathlib (both v4.34.1) prove the dense-graph property for every order through 10. Thus the split-graph theorem for clique part at most 10 is checked by the Lean kernel. Only order 11 relies on three exhaustive programs from two AI model families, their shared nauty `geng` generator, and the paper argument transferring the computation to all graphs. Version 1.4.0 adds no order in Lean. It adds two Lean modules, a gluing lemma for vertex partitions and six further conditional criteria, and it reports an exhaustive computation at order 12 by two programs that found no violation. That computation is not a Lean theorem.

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

Lean proves (theorem `split_graph_tuza_of_dbtl`): if every dense graph on the vertex set $K$ satisfies DBTL, then $G$ satisfies Tuza's inequality. The size of $I$ never enters the DBTL hypothesis. The written argument follows. It is the argument of the Lean proof, and it was re-derived by hand by two AI reviewers from two model families (Claude Opus 5.5 and Codex GPT-6), neither of which is known to have written it (see [Provenance](#provenance-and-ai-assistance)).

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
| DBTL for every dense graph on at most 7 vertices, hence the theorem for $\lvert K \rvert \le 7$ with the Tuza statement's own definitions (`dbtl_of_card_eq_seven`, `dbtl_of_card_le_seven`, `erdos_167_split_card_le_seven`) | Lean kernel proof, same axioms. Covers every graph on the vertex set, so no isomorphism step is needed. Not a new theorem (implied by Uyar's reported $\lvert K \rvert \le 8$ result) | `Erdos167Split/CardSeven.lean` |
| DBTL through order 8 and split-graph Tuza through clique part 8 | Lean kernel proof via a 244-state certificate at order 8. Uyar reported the clique-part-eight result first | `Erdos167Split/CardEight.lean` |
| DBTL through order 9 and split-graph Tuza through clique part 9 | Lean kernel proof via a 2,816-state certificate at order 9 | `Erdos167Split/CardNine.lean` |
| DBTL through order 10 and split-graph Tuza through clique part 10 | Lean kernel proof via a 12,559-state certificate at order 10 | `Erdos167Split/CardTen.lean` |
| Four sufficient bounds on bipartite deletion in strictly dense graphs | Lean kernel proofs and conditional split-graph reductions | `Erdos167Split/OpenGapExt.lean` |
| Conditional DBTL for dense graphs meeting a cut or near-complete criterion | Lean kernel proof | `Erdos167Split/OpenGap.lean` |
| Conditional DBTL at orders 12 and above when deleting at most the packing number of edges leaves a five-cycle-colourable graph | Lean kernel proof | `Erdos167Split/C5HomExclusion.lean` |
| Dense-leaf criterion: $4(m - 3\nu_3) > (n-1)^2 + 4$ implies $\tau_{\mathrm{bip}} = \tau_3 = \nu_3$ | Lean kernel proof, same axioms. A formalised consequence of known ideas | `Erdos167Split/CardSeven.lean` |
| DBTL($n$) for $n = 11$ (0 violations among 509,498,932 dense graphs at $n = 11$) | Exhaustive computation by three programs from two model families (one Claude, two Codex), all three using nauty `geng`. Not certified in Lean. The programs also check $n \le 10$, which Lean now covers | `checkers/` |
| Graph counts: all graphs and dense graphs for each $n \le 11$ | The three programs, and equal to the values computed from OEIS A000088 and A008406 | `checkers/README.md` |
| The 52 dense graphs with $\tau_{\mathrm{bip}} = 2\nu_3 > 0$ on at most 11 vertices are equality cases | Recorded witnesses (cut, packing, cover) plus a Python verifier that recomputes the optima. This checks the listed graphs only. That the list is complete, and that DBTL holds for the other graphs, comes from the enumeration | `checkers/census_checker/` |
| DBTL($n$) for every graph on $\lvert K \rvert$ vertices follows from DBTL for one graph per isomorphism class (needed for $\lvert K \rvert = 11$ and 12) | Paper argument (above), not in Lean | this file, the note |
| The theorem for $\lvert K \rvert \le 10$ | Lean kernel proof from the reduction to the Tuza statement | `Erdos167Split/CardTen.lean` |
| The theorem for $\lvert K \rvert = 11$ | Lean reduction plus the computation plus the paper step above | |
| Gluing along a vertex partition (`glue_two`, `glue_blocks`, `glue_two_from_dbtl`, `dbtl_iff_mixed`) | Lean kernel proof, same axioms. Sufficient budgets: they prove DBTL only when the budget of a partition holds | `Erdos167Split/BlockGluing.lean` |
| DBTL for every graph that is two disjoint six-cliques with at most nine edges between them (`two_cliques_six`) | Lean kernel proof, same axioms. One structural family at order 12; strictly dense with four to nine such edges | `Erdos167Split/BlockGluing.lean` |
| Blocked-case reduction (`dbtl_of_blocked_case`, `split_of_blocked_case`) | Lean kernel proof, same axioms. Conditional: it assumes a mixed packing witness for every blocked graph, and no theorem here provides one | `Erdos167Split/BlockGluing.lean` |
| Six further criteria: $400b \le n^2$; $2b \le n$ for $n \ge 19$ and for $n \ge 11$ outside six edge floors; $b \le 6$ with an edge margin and, for $n \ge 13$, without | Lean kernel proofs, same axioms. Constant and threshold sharpenings of the 1.2.0 and 1.3.0 criteria; they settle no whole order $n \ge 12$ | `Erdos167Split/OpenGapExt2.lean` |
| DBTL(12): 0 violations among 74,542,499,789 dense graphs on 12 vertices | Exhaustive computation by two programs from two AI model families (Claude Opus 5.5 and Codex GPT-6), both using nauty `geng`. Not certified in Lean. The two programs are not part of this repository and were not re-run for this release | this file, section [Order 12 by computation](#order-12-by-computation) |
| The theorem for $\lvert K \rvert = 12$ | Lean reduction plus the order-12 computation plus the paper step above. No Lean proof of the dense property at order 12 | |

The trusted base of the computation is nauty 2.8.9 `geng` (as the generator of isomorphism classes), the C and C++ compilers, and the checkers. The three programs are:

1. `checkers/graph6_checker/`, written by Claude Opus 5.5 from the definitions.
2. `checkers/geng_callback_checker/`, written by Codex (GPT-6) from the definitions, without access to the first program's code.
3. `checkers/census_checker/`, written by Codex (GPT-6) without the first program's C code but with access to its Python reference, its result summary and its Lean bridge, and checked against that summary. It is not a blind replication, and it comes from the same model family as the second program.

So the computation is backed by three programs, two model families and one shared dependency (`geng`). The first two programs pass planted-violation tests, and the first agrees graph by graph with a slow Python brute force on all 1,249 graphs with 3 to 7 vertices. The third reproduces its recorded outputs byte for byte.

## Counts

Counts of isomorphism classes, from all three programs unless stated otherwise. The third program does not run orders 1 and 2, and none of the three counts all graphs at order 11. Order 12 comes from two other programs (next paragraph). Details, the source of each number and run times are in [`checkers/README.md`](checkers/README.md).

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
| 12 | 165,091,172,592 (OEIS) | 74,542,499,789 (OEIS) | 0 (two programs) | 0 (first program) | 6 (first program) |

At $n = 11$ the programs enumerate only the dense edge range, so the total number of graphs there is the OEIS value. An earlier summary of the first program printed `tight=0` for every order-11 slice. That run had been made without the option `-t` that computes equality cases, so those fields were not counts. The first program, rerun with `-t`, finds 11 equality cases at $n = 11$, 5 of them with $\nu_3 > 0$, as do the other two programs, and the 5 positive cases are the same 5 isomorphism classes in all three (checked with nauty `labelg`). All five have $\tau_{\mathrm{bip}} = 8$ and $\nu_3 = 4$. The equality counts do not affect the theorem, which needs only the violation count.

At $n = 12$ two further programs enumerated the dense edge range 34 to 66 only, so the number of all graphs is again the OEIS value. Both read 74,542,499,789 graphs, which equals the sum of the OEIS A008406 values for that range, and both found 0 violations. The first program split the enumeration into 4,000 generator residue classes and the second into 90,001; in both runs the class totals add up to the same number. The first program also counted equality cases: 6 with $\nu_3 = 0$ and none with $\nu_3 > 0$. The second program counted equality cases only on the 2,642,922 graphs that its certificate path did not settle, so the two equality columns at $n = 12$ rest on one program.

## What is not claimed

- Tuza's conjecture in general. It is open.
- Tuza's conjecture for split graphs whose clique part has 13 or more vertices (except those that also have a split partition with at most 12 clique vertices). The order-12 step of the range $|K| = 12$ rests on two programs that are not part of this repository and that no separate session re-ran for this release.
- A Lean certificate of the enumeration, or a Lean proof of the dense property at order 11 or 12. For $|K| = 11$ and $|K| = 12$ the unrestricted theorem uses the Lean reduction and relies on the computation for DBTL. The step from the computation to the Lean hypothesis (isomorphism invariance and completeness of `geng`) is a paper argument.
- An independent check of orders 9 to 11 by a program that does not use `geng`. The validation of this release ran its own generator-free checker only up to order 8. For orders 9 to 11 the evidence is the agreement of the three programs, which all use `geng`, together with the agreement of their graph counts with OEIS. The two programs of the order-12 computation also use `geng`.
- That the reduction method is new. Zeng’s preprint gives a maximum-cut criterion. Traverso Gianini’s Lemma 4 also removes the bases of a maximum host packing and uses König’s theorem on the crossing edges at each host. Uyar's deposit (below) uses König duality for split graphs in a similar way.
- Priority for $|K| \le 8$. Uyar reported that range earlier, in Lean (see below).
- That DBTL holds for every $n$, or that DBTL is necessary for split-graph Tuza. DBTL($n$) for all $n$ would imply Tuza's conjecture for every graph with more than half of all possible edges.
- Novelty of the case $|K| \le 6$, which follows from the result of Botler, Fernandes and Gutiérrez. Uyar’s Lean proof through clique part 8 also covers this case.
- Novelty of the case $|K| \le 7$. It is a special case of Uyar's reported $|K| \le 8$ theorem, and its $K_8$-free part follows from Botler, Fernandes and Gutiérrez. It is a Lean formalisation with the formal-conjectures definitions, not a new theorem.
- That the dense-leaf criterion is a new extremal result. It is a formalised consequence of known ideas, in particular the exchange argument of Liu and Zeng.
- That the blocked-case reduction proves DBTL for any graph by itself. `dbtl_of_blocked_case` and `split_of_blocked_case` assume the mixed packing that they need for every blocked graph; no theorem of this repository provides it.
- That the six further criteria of `OpenGapExt2` are a new method. They sharpen constants and thresholds of the earlier criteria in the same framework. `dbtl_of_card_eq_eleven_tau_bip_le` adds nothing over `dbtl_of_global_phase`, and the six Lean witnesses already satisfy the earlier `Phase` criterion.
- Any whole order $n \ge 12$ for the dense-graph property, in Lean or by a certified enumeration.
- Any result for large orders. The eventual theorem for large clique parts, the cut inequality for graphs with more than half of all pairs outside a maximum packing, and its version for fractional triangle covers are stated and registered by Traverso Gianini (see [Prior work](#prior-work)); this repository states none of them.

## Prior work

These are the earlier results we found on Tuza's conjecture for split graphs and closely related classes, checked on 17 December 2026. This is not a complete literature search. Traverso Gianini’s draft already claimed the theorem for $9 \le |K| \le 11$ as part of a result through clique part 14. Our proof gives an independent confirmation at orders 9 to 11 via DBTL, with Lean kernel proofs at orders 9 and 10. The same draft covers $|K| = 12$, so the order-12 computation reported in 1.4.0 also confirms an earlier claim and is not a new range. For $|K| \le 8$ the result was reported earlier by Uyar (Zenodo, not peer reviewed), and our computation gives an independent confirmation of that range by a different method. Botler, Fernandes and Gutiérrez (2021) covers clique number at most 7. A literature search cannot prove that no earlier result exists. We do not claim that the reduction method is new.

- F. Botler, C. G. Fernandes and J. Gutiérrez, *On Tuza's conjecture for triangulations and graphs with small treewidth*, Discrete Mathematics 344(4) (2021), 112281, [doi:10.1016/j.disc.2020.112281](https://doi.org/10.1016/j.disc.2020.112281), [arXiv:2002.07925](https://arxiv.org/abs/2002.07925). Proves the conjecture for graphs of treewidth at most 6, which implies it for every $K_8$-free chordal graph. Split graphs are chordal, so this covers every split graph with clique number at most 7, in particular every split graph with $|K| \le 6$.
- M. Bonamy, Ł. Bożyk, A. Grzesik, M. Hatzel, T. Masařík, J. Novotná and K. Okrasa, *Tuza's conjecture for threshold graphs*, Discrete Mathematics & Theoretical Computer Science 24(1) (2022), [arXiv:2105.09871](https://arxiv.org/abs/2105.09871). Proves the conjecture for threshold graphs (graphs that are both split graphs and cographs), of any size.
- L. Chahua and J. Gutiérrez, *On Tuza's conjecture in dense graphs*, Discrete Applied Mathematics 377 (2025), 225–233, [doi:10.1016/j.dam.2025.06.049](https://doi.org/10.1016/j.dam.2025.06.049), [arXiv:2405.11409](https://arxiv.org/abs/2405.11409). Proves the conjecture for split graphs on $n$ vertices with minimum degree at least $3n/5$.
- L. Chahua and J. Gutiérrez, *On Tuza's conjecture in co-chain graphs*, [arXiv:2211.07766](https://arxiv.org/abs/2211.07766). States that the conjecture remains open for split graphs and interval graphs.
- A. Uyar, *Tuza's conjecture for all $K_9$-free split graphs, exact König kernelization, and all-order degree-three split graphs in Lean 4*, Zenodo preprint, 3 December 2026 (revised December 2026), [zenodo.org/records/24765086](https://zenodo.org/records/24765086), [doi:10.5281/zenodo.24765086](https://doi.org/10.5281/zenodo.24765086), code at [github.com/aliuyar1234/verified-combinatorics](https://github.com/aliuyar1234/verified-combinatorics/tree/main/38-tuza-split-graphs). Not peer reviewed. It reports a Lean 4 proof (Lean core library only) that every split graph with a specified clique part of size at most 8 satisfies Tuza's inequality, with any neighbourhood types and multiplicities, hence every $K_9$-free split graph. The case $|K| = 8$ is computer-assisted: a Python program generated a pattern-forcing certificate that the Lean kernel checks. It also proves an exact kernelization of split graphs by König duality, a reduction of the same kind as Step 4 of our argument, and it shows that covers built from a bipartition of $K$ alone can fail at $|K| = 8$. That obstruction concerns a different strategy: our reduction first removes the bases $M$ of a maximum cross packing (Step 1) and only then uses a cut. We have not judged the correctness of this deposit.
- Z. Zeng, *Tuza's conjecture for split graphs with an eight-vertex clique part and two neighborhood types*, Preprints.org, August 2026, [preprints.org/manuscript/202608.1304](https://www.preprints.org/manuscript/202608.1304), [doi:10.20944/preprints202608.1304.v1](https://doi.org/10.20944/preprints202608.1304.v1). Not peer reviewed. By its abstract (read through the Crossref record, since the page refused automated access), it proves the conjecture for split graphs with $|K| = 8$ whose triangle-active vertices of $I$ have at most two distinct neighbourhoods in $K$, with any multiplicities, and gives a "maximum-cut criterion" that settles part of the $|K| = 8$ case. We could not access the full text, and that criterion may be related to the reduction used here. Our theorem contains the statement of this result.
- Y. Huang et al., *Épi: Towards a persistent, self-improving agent for autonomous research*, October 2026, [arXiv:2610.24944](https://arxiv.org/abs/2610.24944). A technical report, not peer reviewed, that includes a computer-assisted proof for split graphs with $|K| = 8$ and at most three triangle-active neighbourhood types, with any multiplicities. Our theorem contains the statement of this result.
- MathIsEvenEasier, *Tuza's conjecture for split graphs with two neighborhood types*, October 2026, [github.com/MathIsEvenEasier/tuza-two-types](https://github.com/MathIsEvenEasier/tuza-two-types/tree/27fa3a67f22a05a9fa6bc8cb7ae2604c9323a58b). A Lean proof, not independently reviewed, for split graphs of any clique size whose vertices of $I$ with at least two neighbours in $K$ have at most two distinct neighbourhoods.
- J. P. Traverso Gianini’s registered Lean results include the eventual residual cut implication and Tuza’s inequality for every split partition with clique part at least the tower of height 58. [Palomar registry entry](https://data.palomar-registry.org/entries/PALOMAR-2026-12-04-000062-v1.json). His draft dated 3 December 2026, public in the repository on 4 December, claims the inequality for every split partition with clique part at most 14 using written reductions and exhaustive finite certificates. [Draft, Theorem 3](https://github.com/jtraverso/tuza-norin-sun-palomar/blob/5750fc5303e03bace6719508802949acb113e406/manuscript/tuza-split-draft.md#6-the-small-clique-parts). On 13 December he posted an ongoing investigation claiming the inequality for clique part at least 1,153, with a written proof and exact rational certificates. [Proof ledger](https://github.com/jtraverso/tuza-norin-sun-palomar/blob/ff6cb41ea764a0e308badfa88495d7c4a1aa6f5c/ongoing-investigation/tuza-1153/README.md). Both claims allow an arbitrary independent side. They fall outside the registered Lean theorems, and we have not independently verified either claim. The registry record PALOMAR-2026-12-04-000062 (4 December 2026) registers his Lean proofs of the eventual residual cut implication and of Tuza's inequality for split graphs with a clique part beyond a tower-type bound; the eventual theorem for large clique parts is his. The same draft states it as Theorem 1. Its Theorem 1a is the cut statement for large dense graphs: for all sufficiently large $n$, a graph $J$ with $2|E(J)| \ge \binom n2 + 2\nu_3(J) + 1$ can be made bipartite by deleting at most $2\nu_3(J)$ edges. Its Lemma 7 turns a fractional triangle cover into a bound on the bipartite deletion number. [Draft, Sections 1, 2 and 4](https://github.com/jtraverso/tuza-norin-sun-palomar/blob/5750fc5303e03bace6719508802949acb113e406/manuscript/tuza-split-draft.md). We state none of these results and do not describe the dense statement for large orders as ours. What this repository contributes is the Lean proof for clique part at most 10 with the computations at orders 11 and 12, the conditional criteria, and the block gluing.
- E. W. Weisstein (ed.), *Tuza's conjecture*, MathWorld, updated 16 December 2026, [mathworld.wolfram.com/TuzasConjecture.html](https://mathworld.wolfram.com/TuzasConjecture.html). A survey of Tuza’s conjecture and results for split graphs.

Results on other classes, none of which contains the split graphs with $|K| \le 11$ (a split graph with small $K$ can have unbounded degree and few edges relative to its order). All are 2026 preprints, not peer reviewed as far as we know:

- Z. Liu and Q. Zeng, *Tuza's conjecture under an edge-count condition*, [arXiv:2610.15539](https://arxiv.org/abs/2610.15539): every sufficiently large $n$-vertex graph with at least $n^2/4 - cn$ edges, for each fixed $c < 2$. Equation (16) in its Section 3 states that no triangle of a maximum packing lies inside one side of a bipartition of the remaining graph, proved by exchanging one packed triangle for two. Our dense-leaf proof uses this exchange.
- A. Gupta, *Tuza's conjecture for graphs of maximum degree at most seven*, [arXiv:2608.06538](https://arxiv.org/abs/2608.06538).
- A. Kandasamy, *Tuza's conjecture for graphs of maximum degree at most 10*, [arXiv:2610.15269](https://arxiv.org/abs/2610.15269).
- Y. Tsujimura, *Triangle-overlap cores and density bounds for Tuza's conjecture*, [arXiv:2611.11128](https://arxiv.org/abs/2611.11128): conditions on the number of triangles per edge and on the average degree.
- Y. Chen and Z. Hu, *On Tuza's conjecture for complete 4-partite graphs*, [arXiv:2612.26692](https://arxiv.org/abs/2612.26692).
- S. Wang, *A bound below 2.8 for Tuza's conjecture*, [arXiv:2609.13831](https://arxiv.org/abs/2609.13831): $\tau_3 \le (165/59)\nu_3$ for every graph.

The Lean statement of Tuza's conjecture follows [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures): `SimpleGraph.IsTrianglePacking`, `SimpleGraph.CanBeMadeTriangleFree` and the statement of `Erdos167.erdos_167` in `Erdos167Split/Definitions.lean` have the same text as [`FormalConjectures/ErdosProblems/167.lean`](https://github.com/google-deepmind/formal-conjectures/blob/394fe6236e0e054ec805ded296291503484045c5/FormalConjectures/ErdosProblems/167.lean) and [`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique.lean`](https://github.com/google-deepmind/formal-conjectures/blob/394fe6236e0e054ec805ded296291503484045c5/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique.lean) at commit `394fe62` (17 December 2026). This was checked by comparing the text, not by a Lean proof: this repository depends on Mathlib only.

## Clique part at most 10 in Lean

Ali Uyar first reported a Lean proof for clique part at most 8 on 3 December 2026. Our independent formalisation proceeds by proving DBTL for every dense graph on eight vertices. [Uyar's Zenodo deposit](https://zenodo.org/records/24765086).

For order 9, `dbtl_of_card_eq_nine` covers every graph on nine vertices with at least 19 edges. The certificate records 2,816 states and 28,398 edge tests, all checked by the kernel. A successful branch exhibits edge-disjoint triangles. A missing edge gives a cut, contradicts density, or reduces to an earlier state. The independent validation measured 66.21 seconds for the seven order-nine modules built sequentially with prebuilt dependencies, and 140.18 seconds including all fourteen local modules that existed at the time of that run. Each of the four certificate shards took about 15 seconds and at most 638 MB maximum resident memory.

Version 1.0.0 already established the clique-part-nine case by computation. Version 1.2.0 added a Lean kernel proof at order 9. [Uyar's verification results](https://github.com/aliuyar1234/verified-combinatorics/blob/main/38-tuza-split-graphs/RESULTS.md).

For order 10, the certificate covers the graphs on ten vertices with at least 23 edges. All 12,559 states and 164,397 edge tests are checked by the kernel. A 22-edge witness shows why the strict density threshold matters. Version 1.0.0 already established the clique-part-ten theorem by computation. Version 1.3.0 added a Lean kernel proof at order 10.

## Conditional DBTL criteria

For a dense graph on $n$ vertices, `OpenGap` proves DBTL whenever $3\tau_{\mathrm{bip}}\le n$, hence also when $4\tau_{\mathrm{bip}}\le n$. It also gives local criteria based on the missing crossing pairs of a cut. For example, a cut with $b$ internal edges and $c$ crossing edges suffices when $c+n\ge\lfloor n^2/4\rfloor+2\lceil b/2\rceil+1$. We did not find these criteria in the literature we searched, and they follow from elementary max-cut and Hall arguments. The split-graph corollaries assume DBTL for every dense auxiliary graph on the clique part that fails the respective criterion. Liu and Zeng give an asymptotic bound on the triangle transversal number at a lower density, which leaves the bipartite deletion bound at specific small orders open. [Liu and Zeng](https://arxiv.org/abs/2610.15539).

A graph on $n\ge6$ vertices also satisfies DBTL if it lacks at most $\lfloor n/4\rfloor$ edges of the complete graph. For $n\ge12$ this lies at or above Tuza's classical $7n^2/16$ threshold (equality at $n=12$). This near-complete case is a formalisation of a classical packing argument. [Chahua and Gutiérrez](https://arxiv.org/abs/2405.11409).

For a dense graph $H$ on $n\ge12$ vertices, suppose deleting a nonempty edge set $S$ leaves a graph admitting a homomorphism to the five-cycle. Then $\tau_{\mathrm{bip}}(H)\le2|S|-1$. In particular DBTL holds if $|S|\le\nu_3(H)$, which forces $|S|=\nu_3(H)=\tau_3(H)$. An independently checked 15-vertex example attains the strict bound. At order 11 the formal witness has $\tau_{\mathrm{bip}}=8=2\nu_3$ and $|S|=4$, so ordinary DBTL holds with equality while the improvement by one fails. We found no prior statement of this lemma. It follows from elementary cuts of a five-cycle colouring.

Let $b=\tau_{\mathrm{bip}}(H)$, the fewest edges whose deletion makes $H$ bipartite. For strictly dense $H$, `OpenGapExt` proves DBTL under each of four hypotheses.

| Order $n$ | Sufficient condition |
|---|---|
| $n=12$ | $b\le5$ |
| $n\ge12$ | $18b<7n$ |
| $n\ge75$ | $2b\le n$ |
| Any $n$ | $3600b\le n^2$ |

The four Lean witnesses show that these conditions occur and distinguish their numerical ranges. All four also satisfy the earlier `OpenGap.Phase` criterion. Each split-graph corollary assumes DBTL for the dense auxiliary graphs that its criterion leaves uncovered. The quadratic condition gives an explicit finite-order bound and overlaps in idea with the bipartite-cut argument in Case 2 of Section 3 of Liu and Zeng. [Liu and Zeng](https://arxiv.org/abs/2610.15539).

Order 12 remains open in Lean. Together these criteria settle no whole order $n\ge12$. For example, join two disjoint copies of $K_6$ by a four-edge matching. The resulting 12-vertex graph has 34 edges, just above the density threshold of 33. Every cut fails the local and global cut tests, and 32 pairs are missing. Every triangle lies in one of the cliques, so $\nu_3=8$ and $\tau_3=12$. Deleting at most eight edges cannot leave a five-cycle-colourable graph. Version 1.4.0 settles this graph and its whole family in Lean by another route, the block gluing of `two_cliques_six`; the cut and numerical criteria above still do not reach it.

## Dense-leaf criterion

We also formalise an elementary sufficient condition for equality in Tuza's problem. Let a graph have n vertices, m edges and maximum number ν of edge-disjoint triangles. If 4(m − 3ν) > (n − 1)² + 4, then ν equals both the minimum number of edges meeting all triangles and the minimum number of edges whose deletion makes the graph bipartite. This holds in particular when m > n(n − 1)/4 and n ≥ 12ν + 4. K₄ shows that (n − 1)² + 4 cannot be lowered to (n − 1)² + 3. The proof combines the standard edge bound for non-bipartite triangle-free graphs with an exchange argument of the type used by Liu and Zeng (https://arxiv.org/abs/2610.15539). We present it as a formalised consequence of known ideas, not as a new extremal result.

The idea of the proof: delete the $3\nu$ edges of a maximum packing $P$. What is left is triangle-free (a triangle could be added to $P$) and has more than $(n-1)^2/4 + 1$ edges, so it is bipartite, with sides $X$ and $Y$. Any two vertices on one side have at least two common neighbours in the remaining graph. If a triangle $abc$ of $P$ had all three vertices on one side, then $abw$ and $acw'$, for distinct common neighbours $w$ of $a, b$ and $w'$ of $a, c$, would replace it and give a larger packing. So every triangle of $P$ has exactly one monochromatic edge for $(X, Y)$, and these are all the monochromatic edges. Hence $\tau_{\mathrm{bip}} \le \nu \le \tau_3 \le \tau_{\mathrm{bip}}$.

## Block gluing

Preliminary: statements checked separately, wording review may follow. This section describes `Erdos167Split/BlockGluing.lean` (namespace `Erdos167.BlockGluing`), new in 1.4.0.

For a finite graph $H$ and a vertex set $S$, let $b(S)$ be the smallest number of edges inside $S$ that a cut of all vertices leaves monochromatic, and $p(S)$ the largest number of edge-disjoint triangles of $H$ inside $S$. For $S = V$ these are $\tau_{\mathrm{bip}}(H)$ and $\nu_3(H)$ (`dbtl_iff`). For disjoint $S$ and $T$ with $\ell$ edges between them, `cut_two` gives $b(S \cup T) \le b(S) + b(T) + \lfloor \ell/2 \rfloor$ and `pack_two` gives $p(S) + p(T) \le p(S \cup T)$. Hence `glue_two`: if $S$ and $T$ partition the vertex set and $b(S) + b(T) + \lfloor \ell/2 \rfloor \le 2(p(S) + p(T))$, then $H$ satisfies DBTL. `glue_blocks` says the same for any number of pairwise disjoint blocks. These are sufficient budgets. They prove nothing for a partition whose budget fails.

The unconditional result is `two_cliques_six`: if the vertex set is two disjoint six-cliques with at most nine edges between them, then $H$ satisfies DBTL. Every six-vertex set has $b(S) \le 6$ (`six_cut`) and every six-clique has $p(S) \ge 4$ (`six_pack`), so the budget holds. With four to nine such edges the graph is strictly dense on 12 vertices ($30 + \ell > 33$). Every cut of a six-clique leaves at least six of its edges on one side, so such a graph has $b \ge 12$, beyond every numerical criterion of versions 1.2.0, 1.3.0 and of the next section. The case of exactly four edges is `two_Ksix_plus_Mfour`; its hypothesis is four edges of any kind, not a matching, although two six-cliques joined by a matching of four edges is the standard example. A separate validating session counted 864 strictly dense isomorphism classes in this family: 848 satisfy none of the earlier named criteria and 16 pass the five-cycle-colouring criterion. These are counts of one structural family by a program that is not part of this repository; they are not checked by Lean, and no whole order follows from them.

The remaining theorems concern the partitions whose budget fails. Call $H$ blocked if every bipartition of the vertex set into two nonempty parts fails the budget of `glue_two` (`Blocked`). `dbtl_iff_mixed` says that $H$ satisfies DBTL if and only if some disjoint $S$, $T$ (which need not cover all vertices) carry a packing $R$ of triangles lying in neither side with $\tau_{\mathrm{bip}}(H) \le 2(|R| + p_R(S) + p_R(T))$, where $p_R(S)$ counts only packings in which every triangle shares at most one vertex with every triangle of $R$ (`remaining`). `dbtl_of_blocked_case` is conditional: if every blocked $H$ has such a witness, then $H$ satisfies DBTL. The theorem does not produce the witness, and for a blocked $H$ the witness is equivalent to what is to be proved. `split_of_blocked_case` transfers this to a split graph with clique part $K$, under the same hypothesis for every strictly dense graph on the vertices of $K$. The blocked case is not empty: $K_{6,6}$ with one added edge inside one side is strictly dense on 12 vertices, has $\tau_{\mathrm{bip}} = \nu_3 = 1$, and is blocked, as an exhaustive enumeration of its 2,047 bipartitions during the check of this release showed (a one-off script, not part of this repository). Its witness is a single mixed triangle on the original sides. So the reduction isolates a residual case and does not close it.

## Six further criteria

Preliminary: statements checked separately, wording review may follow. This section describes `Erdos167Split/OpenGapExt2.lean` (namespace `Erdos167.OpenGap`), new in 1.4.0.

Let $b = \tau_{\mathrm{bip}}(H)$ and $m = |E(H)|$ for a strictly dense graph $H$ on $n$ vertices.

| Lean name | Order | Sufficient condition |
|---|---|---|
| `dbtl_of_sq_ge_400_tau_bip` | any $n$ | $400b \le n^2$ |
| `dbtl_of_n_ge_two_tau_bip_ge_19` | $n \ge 19$ | $2b \le n$ |
| `dbtl_of_n_ge_two_tau_bip_margin` | $n \ge 11$ | $2b \le n$, and $m$ at least 29, 35, 49, 55, 62, 78 at $n = 11, 12, 14, 15, 16, 18$ |
| `dbtl_of_tau_bip_le_six_margin` | $n \ge 11$ | $b \le 6$ and $\lfloor n^2/4 \rfloor + b + 5 \le m + n$ |
| `dbtl_of_card_ge_thirteen_tau_bip_le_six` | $n \ge 13$ | $b \le 6$ |
| `dbtl_of_card_eq_eleven_tau_bip_le` | $n = 11$ | $b \le 4$ |

The three theorems `split_graph_tuza_of_sq_ge_400_tau_bip`, `split_graph_tuza_of_n_ge_two_tau_bip_ge_19` and `split_graph_tuza_of_n_ge_two_tau_bip_margin` are the conditional split-graph reductions for the first three criteria. Each assumes DBTL for the strictly dense auxiliary graphs on the clique part that its criterion leaves uncovered. None of them is an unconditional split-graph theorem.

These are constant and threshold sharpenings of the four criteria of the section before the dense-leaf criterion, obtained in the same two-stage greedy framework. They are not a new method. The quadratic constant improves from 3600 to 400. The linear criterion $2b \le n$ starts at $n = 19$ instead of 75, and at $n \ge 11$ outside six edge floors, which exclude exactly $(n, m) = (11, 28), (12, 34), (14, 46), (14, 47), (14, 48), (15, 53), (15, 54), (16, 61), (18, 77)$. The order-eleven criterion is a corollary of `dbtl_of_global_phase` and adds no coverage over it; the order-19 and the order-13 criteria are special cases of the two margin theorems. The quadratic criterion first adds coverage beyond the linear ones at $n = 201$, and it overlaps in idea with the bipartite-cut argument in Case 2 of Section 3 of Liu and Zeng, as the 1.3.0 criterion does. [Liu and Zeng](https://arxiv.org/abs/2610.15539).

Six theorems, `witness_11`, `witness_11_b6`, `witness_12_b6`, `witness_13`, `witness_20` and `witness_202`, exhibit graphs with $(n, m, b)$ equal to $(11, 34, 4)$, $(11, 36, 6)$, $(12, 42, 6)$, $(13, 48, 6)$, $(20, 110, 10)$ and $(202, 10{,}303, 102)$. Each is strictly dense, below $7n^2/16$, satisfies its new criterion and fails the earlier numerical bound named in its statement. All six are a complete bipartite graph plus $b$ internal edges. They therefore already satisfy the earlier `Phase` criterion. They show that the numerical conditions occur and separate them from each other; they do not show that the new criteria are needed.

Order 12 remains open in Lean, and no whole order $n \ge 12$ is settled. For example, at $n = 18$ and $m = 77$ the numerical criteria of versions 1.2.0, 1.3.0 and this section reach only $b \le 6$; the three pairs $b = 7, 8, 9$ with $2b \le 18$ remain uncovered.

## Order 12 by computation

Two programs each checked DBTL for every dense graph on 12 vertices, that is for every graph with 34 to 66 edges. Both enumerate isomorphism classes with nauty 2.8.9 `geng`, restricted to that edge range. The first is the order-12 version of the first checker above, with wider edge masks; it gives the same dense, violation and equality counts as the checker in this repository up to order 10. The second was written separately. By its author's account it did not open the code or the outputs of the first until its controls were finished. For each graph, a program either establishes the inequality by a cut and a packing or by a shortcut that its controls showed to be safe, or it decides the graph by an exact search. On a violation a run stops and records the graph. The first program used an exact search with a fast path for graphs that provably pass. The second program certified 74,539,856,867 graphs by a heuristic colouring and packing whose validity it re-checked edge by edge, and decided the other 2,642,922 by an exact search. Both found 0 violations over 74,542,499,789 graphs, the sum of the OEIS A008406 counts for 34 to 66 edges. The first program split the enumeration into 4,000 generator residue classes, the second into 90,001. In both runs the class totals add up to the same number.

The controls of the first program were: the sparse graphs at orders 5 to 7, where both modes found the 1, 3 and 19 violations that exist below the density threshold; a planted violation padded to 12 vertices; the order-10 equality counts of the checker in this repository, reproduced by the fast path; and fast against exact mode on one whole residue class (12,987,575 graphs), with agreement. The controls of the second program compared it graph by graph with a separate Python reference on all 13,595 graphs on 3 to 8 vertices, planted a violation, regenerated one whole residue class of its own split (13,550 graphs) and checked it in both of its modes, and ran all 6,002,584 dense graphs on 10 vertices with no violation. The first program was written by a Claude Opus 5.5 agent and the second by a Codex (GPT-6) agent. Both use `geng`, so order 12 has the same shared dependency as order 11, with two programs where order 11 has three. The two programs and their outputs are not part of this repository, no separate session re-ran them for this release, and neither run is certified in Lean.

By the Lean-verified reduction and the paper isomorphism step, this gives Tuza's inequality for every split graph with a split partition whose clique part has at most 12 vertices, as a computer-assisted result whose order-12 step rests on these two programs. We describe DBTL(12) as verified by exhaustive computation, two programs. It is not a theorem of the Lean development in this repository.

## Lean theorems

### Namespace `Erdos167.SplitTuza` (version 1.0.0, unchanged)

All names in this table are in namespace `Erdos167.SplitTuza`. Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound` (checked by `Audit.lean`).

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

`Erdos167Split/Reduction.lean` is its development file with the namespace `Erdos167.DBTLPrep` renamed to `Erdos167.SplitTuza` and some documentation comments rewritten. After removing comments, the two files differ only in the `namespace` and `end` lines. `Erdos167Split/Definitions.lean` is unchanged from its development file.

### Namespace `Erdos167.CardSeven` (new in 1.1.0)

Notation: $H$ is a finite graph with $n$ vertices and $m$ edges, $\nu_3(H)$ is `Erdos167.trianglePackingNumber H` (the maximum size of an edge-disjoint triangle packing), $\tau_3(H)$ is `Erdos167.triangleTransversalNumber H`, and for a vertex set $A$, $\mathrm{mono}(A)$ is the number of edges of $H$ with both ends in $A$ or both outside $A$ (`(H.edgeFinset \ cutEdges H A).card`). `SatisfiesDBTL`, `cutEdges` and `IsTrianglePacking` inside $H$-statements are those of `Erdos167.DBTLPrep`. The natural-number subtractions $m - 3\nu_3$ and $n - 1$ are harmless here: $m \ge 3\nu_3$ always, and the hypotheses fail for $n = 0$. Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound` (checked by `Audit.lean`).

| Lean name | Statement in plain mathematics |
|---|---|
| `erdos_167_split_card_le_seven` | Let $G$ be a finite graph and $K$ a set of at most 7 vertices such that $K$ is a clique and its complement is independent. If every edge-disjoint triangle packing of $G$ has at most $k$ triangles, then $G$ can be made triangle-free by deleting at most $2k$ edges. Stated with `SimpleGraph.IsTrianglePacking` and `SimpleGraph.CanBeMadeTriangleFree` of `Erdos167Split/Definitions.lean` |
| `dbtl_of_card_le_seven` | Every graph $H$ on $n \le 7$ vertices with $2m > \binom{n}{2}$ satisfies DBTL: some vertex set $A$ and edge-disjoint triangle packing $P$ have $\mathrm{mono}(A) \le 2\lvert P \rvert$ |
| `dbtl_of_card_eq_seven` | The same for $n = 7$ exactly, that is, for every graph on 7 vertices with at least 11 edges |
| `mono_deletion` | For every vertex set $A$, $H$ can be made triangle-free by deleting $\mathrm{mono}(A)$ edges (the monochromatic ones). So $\tau_3 \le \tau_{\mathrm{bip}}$ |
| `dense_leaf_floor` | If $P$ is an edge-disjoint triangle packing with $\lvert P \rvert = \nu_3(H)$ and $(n-1)^2 + 4 < 4(m - 3\lvert P \rvert)$, then some vertex set $A$ has $\mathrm{mono}(A) \le \lvert P \rvert$ |
| `dense_leaf_mono_le_packing` | The same conclusion under the hypothesis $(n-1)^2 + 8 \le 4(m - 3\lvert P \rvert)$ |
| `dense_leaf_equalities` | If $(n-1)^2 + 4 < 4(m - 3\nu_3)$, then some $A$ has $\mathrm{mono}(A) = \nu_3$, every $A$ has $\mathrm{mono}(A) \ge \nu_3$, $H$ can be made triangle-free by deleting $\nu_3$ edges, and $\tau_3 = \nu_3$. So $\tau_{\mathrm{bip}} = \tau_3 = \nu_3$ |
| `dense_leaf_bound` | If $2m > \binom{n}{2}$ and $n \ge 12\nu_3 + 4$, then $(n-1)^2 + 4 < 4(m - 3\nu_3)$ |
| `dbtl_of_dense_leaf` | If $2m > \binom{n}{2}$ and $n \ge 12\nu_3 + 4$, then $H$ satisfies DBTL |
| `dense_leaf_top_four` | For $K_4$: $4(m - 3\nu_3) = (4-1)^2 + 3$, every $A$ has $\mathrm{mono}(A) \ge 2$, and some $A$ has $\mathrm{mono}(A) = 2$. So $\tau_{\mathrm{bip}}(K_4) = 2 > 1 = \nu_3(K_4)$, and the constant 4 in the criterion cannot be replaced by 3 |
| `cutEqIntegralPrep` | `cutEdges` of `Erdos167Split/IntegralPrep.lean` equals `cutEdges` of `Erdos167Split/DBTLPrep.lean` |
| `dbtlEqIntegralPrep` | `SatisfiesDBTL` of `IntegralPrep` equals `SatisfiesDBTL` of `DBTLPrep` |
| `dbtlEqFurediPrep` | `SatisfiesDBTL` of `FurediPrep` equals `SatisfiesDBTL` of `DBTLPrep` |
| `dbtlEqRegime3Prep` | `SatisfiesDBTL` of `Regime3Prep` equals `SatisfiesDBTL` of `DBTLPrep` |

`Erdos167Split/CardSeven.lean` is its development file with five import lines changed to the module names of this repository and a header comment added. `Erdos167Split/IntegralPrep.lean`, `FurediPrep.lean` and `Regime3Prep.lean` are development files with only their header comment rewritten. These three supporting modules contain further lemmas (for example fractional bounds and Tuza's inequality for $\nu_3 \le 1$). The kernel checks them as part of the build, but only the declarations listed in `Audit.lean` are claims of this repository.

`Erdos167Split/DBTLPrep.lean` has the same Lean code as `Erdos167Split/Reduction.lean` under the original namespace `Erdos167.DBTLPrep` (only the header comment differs from the development file). The two files are kept side by side because `CardSeven.lean` and the statements of its theorems use the names `Erdos167.DBTLPrep.SatisfiesDBTL` and `Erdos167.DBTLPrep.cutEdges`. Renaming them to `Erdos167.SplitTuza` would have changed either the validated statements of `CardSeven` or the names of version 1.0.0. The 21 public declarations of the two namespaces have the same statements up to the namespace (checked by printing them). `Erdos167Split/Definitions.lean` is byte-identical to the development file that `CardSeven.lean` imports, so it is reused, not duplicated.

### Theorems added in 1.2.0

| Namespace under `Erdos167` | Main results |
|---|---|
| `CardEight`, `CardNine` | `erdos_167_split_card_le_eight` and `erdos_167_split_card_le_nine` for clique parts given as finite sets, with corresponding `_set` versions. The order-nine witnesses include two five-cliques sharing a vertex (equality) and a sparse blow-up of the five-cycle (failure without density). |
| `OpenGap` | `reservation`, `dbtl_of_global_phase`, `dbtl_of_n_ge_three_tau_bip`, `dbtl_of_near_clique` and conditional split-graph reductions. |
| `C5HomExclusion` | `c5_hom_strict_dbtl_ge_twelve`, `c5_hom_satisfiesDBTL_ge_twelve` and `sharpness_eleven`. |

### Theorems added in 1.3.0

| Module | Main declarations |
|---|---|
| `CardTen` | `dbtl_of_card_eq_ten`, `dbtl_of_card_le_ten`, `erdos_167_split_card_le_ten` and its `_set` formulation. Separate witnesses cover the strict density boundary, equality, a sparse graph and the packing number of the complete graph. |
| `OpenGapExt` | Four DBTL criteria, four conditional split-graph reductions and four existence witnesses for the bounds above. |

### Theorems added in 1.4.0

Preliminary: statements checked separately, wording review may follow. Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound` (checked by `Audit.lean`). In the table, $b(S)$, $p(S)$ and the links are as in the section on block gluing, and $\tau_{\mathrm{bip}}$, $m$, $n$ as in the section on the six further criteria.

| Module | Lean name | Statement in plain mathematics |
|---|---|---|
| `BlockGluing` | `bestCut`, `cutBound` | Every vertex set $S$ has a cut attaining $b(S)$, and every cut costs at least $b(S)$ on $S$ |
| `BlockGluing` | `bestPack`, `packBound` | Every vertex set $S$ has a triangle packing inside $S$ of size $p(S)$, and none inside $S$ is larger |
| `BlockGluing` | `dbtl_iff` | $H$ satisfies DBTL if and only if $\tau_{\mathrm{bip}}(H) \le 2\nu_3(H)$ |
| `BlockGluing` | `cross_mem` | A pair is a cut edge of $A$ exactly when it is an edge with one end in $A$ and the other outside |
| `BlockGluing` | `edge_sum` | For disjoint $S$, $T$: the edges inside $S \cup T$ are those inside $S$, those inside $T$ and the links |
| `BlockGluing` | `cut_two` | For disjoint $S$, $T$: $b(S \cup T) \le b(S) + b(T) + \lfloor \ell/2 \rfloor$ |
| `BlockGluing` | `pack_two` | For disjoint $S$, $T$: $p(S) + p(T) \le p(S \cup T)$ |
| `BlockGluing` | `glue_two` | If $S$, $T$ partition the vertices and $b(S) + b(T) + \lfloor \ell/2 \rfloor \le 2(p(S) + p(T))$, then DBTL |
| `BlockGluing` | `blocks` | For pairwise disjoint blocks with union $U$: the numbers $p$ add to at most $p(U)$, and $2b(U) + \sum m_i \le 2\sum b_i + m(U)$ |
| `BlockGluing` | `glue_blocks` | If the blocks cover the vertices and $\sum b_i + \lfloor (m - \sum m_i)/2 \rfloor \le 2 \sum p_i$, then DBTL |
| `BlockGluing` | `six_cut` | Every six-vertex set $S$ has $b(S) \le 6$ |
| `BlockGluing` | `six_pack` | Every six-clique $S$ has $p(S) \ge 4$ |
| `BlockGluing` | `two_cliques_six` | Two disjoint six-cliques that cover the vertices, with at most nine links: DBTL |
| `BlockGluing` | `two_Ksix_plus_Mfour` | The same with exactly four links of any kind |
| `BlockGluing` | `reserve` | For disjoint $S$, $T$ and every packing $R$: $|R| + p_R(S) + p_R(T) \le \nu_3(H)$ |
| `BlockGluing` | `dbtl_iff_mixed` | DBTL holds if and only if some disjoint $S$, $T$ carry a packing $R$ of triangles in neither side with $\tau_{\mathrm{bip}}(H) \le 2(|R| + p_R(S) + p_R(T))$ |
| `BlockGluing` | `glue_two_from_dbtl` | If $S$, $T$ partition the vertices, each satisfies $b \le 2p$, and $\lfloor \ell/2 \rfloor \le (b(S) \bmod 2) + (b(T) \bmod 2)$, then DBTL |
| `BlockGluing` | `dbtl_of_blocked_case` | Conditional: if every blocked graph has a mixed witness on some bipartition, then DBTL |
| `BlockGluing` | `split_of_blocked_case` | Conditional split-graph reduction under the same hypothesis for every strictly dense graph on the clique part |
| `OpenGapExt2` | `dbtl_of_sq_ge_400_tau_bip` | Strictly dense with $400\tau_{\mathrm{bip}} \le n^2$: DBTL |
| `OpenGapExt2` | `dbtl_of_n_ge_two_tau_bip_ge_19` | Strictly dense, $n \ge 19$, $2\tau_{\mathrm{bip}} \le n$: DBTL |
| `OpenGapExt2` | `dbtl_of_n_ge_two_tau_bip_margin` | Strictly dense, $n \ge 11$, $2\tau_{\mathrm{bip}} \le n$, and the six edge floors of the table above: DBTL |
| `OpenGapExt2` | `dbtl_of_tau_bip_le_six_margin` | Strictly dense, $n \ge 11$, $\tau_{\mathrm{bip}} \le 6$, $\lfloor n^2/4 \rfloor + \tau_{\mathrm{bip}} + 5 \le m + n$: DBTL |
| `OpenGapExt2` | `dbtl_of_card_ge_thirteen_tau_bip_le_six` | Strictly dense, $n \ge 13$, $\tau_{\mathrm{bip}} \le 6$: DBTL |
| `OpenGapExt2` | `dbtl_of_card_eq_eleven_tau_bip_le` | Strictly dense, $n = 11$, $\tau_{\mathrm{bip}} \le 4$: DBTL; a corollary of `dbtl_of_global_phase` |
| `OpenGapExt2` | `split_graph_tuza_of_sq_ge_400_tau_bip` | Conditional split-graph reduction for $400b \le n^2$ at any order of the clique part |
| `OpenGapExt2` | `split_graph_tuza_of_n_ge_two_tau_bip_ge_19` | Conditional split-graph reduction for $n \ge 19$, $2b \le n$ |
| `OpenGapExt2` | `split_graph_tuza_of_n_ge_two_tau_bip_margin` | Conditional split-graph reduction for $n \ge 11$, $2b \le n$ outside the six edge floors |
| `OpenGapExt2` | `witness_11`, `witness_11_b6`, `witness_12_b6`, `witness_13`, `witness_20`, `witness_202` | Graphs with $(n, m, b)$ equal to $(11, 34, 4)$, $(11, 36, 6)$, $(12, 42, 6)$, $(13, 48, 6)$, $(20, 110, 10)$, $(202, 10{,}303, 102)$: strictly dense, below $7n^2/16$, meeting the new criterion and failing the earlier numerical bound |

## Repository layout

| Path | Content |
|---|---|
| `Erdos167Split.lean` | Root module |
| `Erdos167Split/Definitions.lean` | Statement of Tuza's conjecture and its definitions (text as in formal-conjectures), with basic lemmas |
| `Erdos167Split/Reduction.lean` | König's theorem, the reduction, DBTL for at most 6 vertices |
| `Erdos167Split/Statement.lean` | The reduction restated with the definitions of `Definitions.lean` |
| `Erdos167Split/CardSeven.lean` | DBTL for at most 7 vertices, the theorem for $\lvert K \rvert \le 7$, the dense-leaf criterion |
| `Erdos167Split/DBTLPrep.lean` | The code of `Reduction.lean` under the namespace `Erdos167.DBTLPrep`, used by `CardSeven.lean` |
| `Erdos167Split/IntegralPrep.lean`, `FurediPrep.lean`, `Regime3Prep.lean` | Supporting lemmas imported by `CardSeven.lean` |
| `Erdos167Split/CardEight.lean`, `Erdos167Split/CardNine.lean` | DBTL and split-graph conclusions through clique parts 8 and 9 |
| `Erdos167Split/CardNine/` | Certificate definitions, tables and four kernel-checked shards |
| `Erdos167Split/OpenGap.lean`, `Erdos167Split/C5HomExclusion.lean` | Conditional dense-graph results |
| `Audit.lean` | `#print axioms` for the public theorems |
| `checkers/` | The three DBTL checkers, their tests, expected counts, recorded outputs and equality witnesses (see `checkers/README.md`) |
| `paper/` | Short note with the theorem, the proof of the reduction and the computation |
| `Erdos167Split/CardTen.lean`, `Erdos167Split/CardTen/` | Order-ten proof, witnesses, certificate tables and twenty shards |
| `Erdos167Split/OpenGapExt.lean` | Four further conditional DBTL criteria |
| `Erdos167Split/BlockGluing.lean` | Local cuts and packings on a vertex partition, the family of two six-cliques, the conditional blocked-case reduction |
| `Erdos167Split/OpenGapExt2.lean` | Six further conditional DBTL criteria with sharper constants and thresholds |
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

1. scans the Lean sources for `sorry`, `admit`, `native_decide`, `unsafe`, `axiom` and `opaque` declarations, `implemented_by`, `extern`, `ofReduceBool` and `set_option`, outside comments,
2. runs `lake build` and fails on any error or warning,
3. runs `lake env lean Audit.lean` and fails unless every listed theorem (171 since 1.4.0) uses only `propext`, `Classical.choice` and `Quot.sound`, and fails unless all 36 theorems added in 1.4.0 are in the output,
4. downloads nauty 2.8.9 (checking its SHA-256) and builds `geng` and the three checkers,
5. runs the planted-violation tests of the first two checkers, checks the SHA-256 sums of the third checker's recorded files, and runs the two Python verifiers of the recorded equality witnesses,
6. runs the three checkers on every order $n \le 9$ (the third from $n = 3$) and compares the counts with `checkers/expected_counts.tsv` (for the first checker also the $\tau_{\mathrm{bip}}$ histogram and the SHA-256 of each `geng` stream, for the third its recorded output, byte for byte),
7. checks that the note is present,

and prints `VERIFY_OK` as its last line when everything passes.

The 23 order-ten Lean modules add about 150 seconds on four cores with prebuilt dependencies. The highest measured resident memory for a single Lean process was about 7.4 GB. The two modules added in 1.4.0 took 6 to 10 s (`BlockGluing`) and 16 s (`OpenGapExt2`) in two runs on a 16-core machine with prebuilt dependencies; their memory use was not measured.

The computational cross-check at order 10 and the enumeration at order 11 are separate commands (after `./verify.sh` or `checkers/fetch_nauty.sh`). The last argument is the number of parallel processes.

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
- `Erdos167Split/CardSeven.lean` and its supporting modules (new in 1.1.0) were written by AI agents of the same multi-agent setup. A separate Claude Opus 5.5 session validated them before release: it rebuilt them from a clean tree, checked the axioms of all 14 public declarations, read their statements, re-derived the dense-leaf proof by hand and checked the prior work. It asked for the wording used in the sections on the clique part at most 7 and the dense-leaf criterion.
- Claude Opus 5.5 assembled this repository, wrote the restatement file `Erdos167Split/Statement.lean`, the scripts around the checkers, `checkers/census_checker/verify_certificates.py` and the note, and reran the first checker at order 11.
- `Erdos167Split/OpenGapExt2.lean` and `Erdos167Split/BlockGluing.lean` (new in 1.4.0) were written by AI agents of the same setup. Before this release two separate sessions validated them, one per module, without access to each other's work: Gemini 4 Neon for `OpenGapExt2.lean` (rebuilt it from a clean tree, checked the axioms of all 15 public theorems and of every declaration of the module, compared the statements with their plain form, recomputed the six witnesses and the coverage of the criteria) and Codex (GPT-6) for `BlockGluing.lean` (rebuilt it from a clean tree, checked the axioms of all 21 public theorems, recomputed the optima of six example graphs and counted the two-clique family with its own programs). Each asked for the wording of its section and for docstrings; those fixes are applied. Neither session re-checked the other's module.
- The order-12 computation (reported in 1.4.0) was run by two AI agents from two model families (the first program by Claude Opus 5.5, the second by Codex GPT-6). By its own account the second did not open the first program's code or outputs until its controls were finished. Neither program is in this repository. No separate session re-ran them for this release: the agent that assembled 1.4.0 (GLM) read the two run directories, summed the per-class result files of both runs, and compared the totals with OEIS.
- A GLM agent assembled version 1.4.0: it packaged the two modules with the fixes of the two validation reports, wrote the docstrings and the new sections, and ran the build and the audit. Before publication a separate Claude session (Claude Fable 5.2) reviewed the assembled commit: it compared the two modules with their validated sources line by line, checked the 36 theorem names against the declarations, `Audit.lean` and `verify.sh`, read the build log, re-read the final totals of both order-12 runs on the machine that ran them, and corrected the description of the order-12 programs (their model families and two of their controls) and the prior-work sentence on $|K| = 12$. It did not rebuild after these wording corrections, which touch this file only. No human review is recorded for this version.

The Lean results are checked by the Lean kernel with standard axioms only. The computation is checked by three programs, not by Lean. No independent human review is recorded. Before publication a separate Claude Opus 5.5 session validated the release: it read the code of the three checkers against the Lean statement (without running them), re-derived the reduction and the isomorphism step, recomputed DBTL up to order 8 with its own program without `geng`, and checked the prior work. It found no mathematical error and asked for wording fixes, which are applied here.

## Changes in 1.4.0

- Added `Erdos167Split/BlockGluing.lean` (namespace `Erdos167.BlockGluing`, 21 public theorems): gluing local cuts and packings along a vertex partition, DBTL for two six-cliques with at most nine links, and the conditional blocked-case reduction.
- Added `Erdos167Split/OpenGapExt2.lean` (namespace `Erdos167.OpenGap`, 15 public theorems): the quadratic criterion $400b \le n^2$ instead of $3600b \le n^2$, the linear criterion $2b \le n$ from $n = 19$ instead of $75$ and from $n = 11$ outside six edge floors, $b \le 6$ with and without margin, $b \le 4$ at $n = 11$, with witnesses.
- Reported the exhaustive computation at order 12 by two programs (0 violations over 74,542,499,789 dense graphs). It is not in Lean and its programs are not in this repository.
- `Audit.lean` and `verify.sh` audit the 36 new theorems and scan the two new modules. `verify.sh` stops if one of them is missing.
- Applied the audit of 17 December 2026: the two "independent" wordings at the top and in the reduction section name the reviewers, the build-time sentence says which modules it counted, the development file names are gone from this file, and the note in `paper/` says in its introduction what it describes. The tag v1.3.0 is not moved.
- The prior-work section names the registered eventual theorem, the cut statement for large dense graphs and the fractional version as Traverso Gianini's. The note's prior-work paragraph, which still described that draft as unread, now agrees with this file.
- The names and statements of all theorems of versions 1.0.0 to 1.3.0 are unchanged.

## Changes in 1.3.0

- Extended the kernel-checked proof to clique part 10. Only order 11 still relies on the exhaustive programs and the isomorphism argument.
- Added four conditional dense-graph criteria, their split-graph reductions and witnesses. The audit covers all 32 new main-file declarations and the certificate internals.

## Changes in 1.2.0

- Extended the Lean proof through clique part 9 with kernel-checked certificates for orders 8 and 9. The computation supplies the remaining orders 10 and 11.
- Added conditional DBTL results for cuts, near-complete graphs and five-cycle-colourable residues. The table above lists the main theorems.
- Extended the axiom audit and the source scan to the new modules. The note in `paper/` describes the original release.

## Changes in 1.1.0

- Added `Erdos167Split/CardSeven.lean` (namespace `Erdos167.CardSeven`, 14 public theorems) and the four modules it imports: `DBTLPrep.lean`, `IntegralPrep.lean`, `FurediPrep.lean`, `Regime3Prep.lean`. Lean now proves DBTL for at most 7 vertices and the theorem for $|K| \le 7$, and the dense-leaf criterion.
- `Audit.lean` and `verify.sh` audit the 14 new theorems. The source scan of `verify.sh` also rejects `set_option`, `opaque` declarations and `ofReduceBool`.
- The evidence table, the first paragraph, the Lean theorem list, "What is not claimed" and the provenance were updated. The theorem for $9 \le |K| \le 11$, the computation, the checkers and their recorded outputs are unchanged.
- The names and statements of all theorems of version 1.0.0 are unchanged (checked by printing every public declaration of `Definitions.lean`, `Reduction.lean` and `Statement.lean` before and after).
- The note in `paper/` is unchanged. It describes the Lean coverage of version 1.0.0 ($|K| \le 6$).

## Citation

See `CITATION.cff`.

## License

Copyright 2026 Nicolas Fernando Martini. Licensed under the [Apache License, Version 2.0](LICENSE).
