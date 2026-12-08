-- Prove2me | Theorems.hex_f3.hex_93.Thm_ParSparseBlossom_theorem_S33
-- name    : ParSparseBlossom.theorem_S33
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:24:57.60749+00:00
-- url     : https://prove2.me/theorems/f393c9c3-0c5e-59fe-9153-0b817586ccba
-- title:
--   Theorem S33 (= Theorem 1) — parallel sparse blossom gives the same decoding result as global sparse blossom (corrected: diverging scales)
-- statement:
--   Fix a finite detector graph $G=(V,E)$ with even positive integer weights and a nonempty set $D$ of detection events induced by a faulty-edge set $N$. Let the clustering parameters satisfy the conditions of Lemmas S22 and S26 (p. 37): edge scales with (S47) and $d^E_k\to\infty$, vertex scales with (S37) and (S148), related by the conversion of Lemma S29, $d^V_k\ge d^E_k+w_{\max}$ and $b^V_k\le b^E_k-w_{\max}$. Then for every tie-breaking rule:
--   1. Algorithm 1 terminates and constructs a hierarchical clustering of $D$ (a hierarchy of processing clusters, Theorem 4);
--   2. sparse blossom runs independently on the clusters of each level: every level-$k$ executing SB cluster stops before it merges with a distinct executing SB cluster of level $\ge k$;
--   3. Algorithm 2 (the hierarchical execution of this hierarchy) and global sparse blossom on $D$ both terminate and produce the same matching result and the same decoding result.
--
--   Differences from the source:
--   - reading: "there is an algorithm that constructs a hierarchical clustering of D such that …" → the statement for Algorithms 1 and 2 with the parameter conditions of Sec. S7 (p. 37); reason: an existential reading is satisfied by the one-cluster hierarchy; the proof (S185)-(S189) is about Algorithms 1 and 2
--   - correction: clustering parameters satisfying the conditions of Lemmas S22 and S26 (no growth condition) → adds d^E_k → ∞ (hence d^V_k → ∞); reason: needed for Lemma S31 (every detection event in some error cluster) and Theorem 4 (termination of Algorithm 1); every parameter choice of the paper diverges; excluded cases: bounded d^E_k
--   - reading: conditions of Lemma S22 (S124) and of Lemma S26 (S148) on unrelated edge and vertex scales → (S148) for the vertex scales and the Lemma S29 conversion d^V_k ≥ d^E_k + w_max, b^V_k ≤ b^E_k − w_max; (S124) dropped as implied; reason: the proof applies Lemma S30 with P(N_{k,i}) converted by Lemma S29; with the conversion, (S148) implies (S124), so (S124) adds no constraint
--   - reading: "the same decoding result" → SameDecoding: equal matching results and equal predicted observable flips for every observable labelling and path selection; reason: the decoding output is a function of the matching result
--   - reading: the observed detection events D (SI notation: N ⊆ E denotes the faulty-edge set that induces D, p. 17) → D = W.syndrome N, the non-boundary vertices of odd degree in a faulty-edge set N; reason: standing notation of the Supplementary Information; excluded: detection-event sets induced by no edge set (for those global sparse blossom need not stop)
--   - reading: hierarchical execution rule (pp. 10-11, 31): all active processing clusters above the stopping level run concurrently; stopped configurations are inherited, touched ones absorbed → level-sequential execution: at level k each cluster runs from fresh trees on its detection events (those not already in an inherited configuration) together with all configurations inherited from lower levels; touched configurations are absorbed into its stopped configuration; reason: concurrency of different levels changes only the runtime, which the proofs charge level by level ((S236)); detection events shared with a lower-level cluster continue from their inherited state
--   - reading: sparse blossom of Ref. [20], described informally in Sec. S1 (graph-fill regions, events (a)-(g), δ = 1) → the event-driven blossom dynamics of ParSparseBlossom.SparseBlossom: regions collide when d_V(u, v) ≤ cover(u) + cover(v), boundary hits when d_V(u, V_bd) ≤ cover(u), events (a)-(g) processed one at a time at each integer time, then outer radii +1 and inner radii −1, stop when no alternating tree remains; reason: the paper prints no formal model; this is the primal-dual model of Sec. S1 with uniform dual update δ = 1 and regions represented by their radii
--   - reading: simultaneous events are processed by the implementation in an unspecified order → every tie-breaking rule given by an injective ranking ρ of event keys (a detector pair, a detector and the boundary, an imploding node); at each time the enabled event of least rank is processed; reason: the source does not fix the order; the statement is required for every rule that depends only on the objects an event involves; rules that depend on the global history of a priority queue are not covered
--   - reading: edge weights scaled to even integers so that all sparse-blossom events occur at integer times (p. 4, Sec. S1), a standing convention not repeated in the statement → hypothesis EvenWeights (every weight is 2m, m ≥ 1 a natural number); reason: the standing convention of the paper for every sparse-blossom statement (Definition S17 relies on it)
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Theorem S33, p. 36

import Mathlib
import Definitions.hex_87.hex_76.Def_ParSparseBlossom_ParallelDecoder
import Definitions.hex_c7.hex_a1.Def_ParSparseBlossom_Parameters

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

namespace ParSparseBlossom

open WGraph

/-- Theorem S33 = Theorem 1 (arXiv:2609.12262v1, pp. 36-37, 6), correctness of parallel sparse
blossom (corrected: diverging diameter scales): fix a finite detector graph with even positive
integer weights and a nonempty set `D` of detection events induced by a faulty-edge set `N`. Choose
clustering parameters satisfying the conditions of Lemmas S22 and S26 (p. 37): vertex scales with
(S37) and (S148), edge scales with (S47), related by the conversion of Lemma S29
(`d^V_k ≥ d^E_k + w_max`, `b^V_k ≤ b^E_k - w_max`, which with (S148) implies Lemma S22's condition),
with `d^E_k → ∞`. Then
for every tie-breaking rule: Algorithm 1 terminates and constructs a hierarchical clustering of `D`
(Theorem 4); sparse blossom runs independently on the clusters of each level (every level-`k`
executing SB cluster stops before merging with a distinct one of level `≥ k`); and Algorithm 2
(hierarchical execution) produces the same matching result and the same decoding result as global
sparse blossom on `D`. -/
theorem theorem_S33 {V : Type*} [Fintype V] (W : WGraph V) (hpos : W.PosWeights)
    (hev : W.EvenWeights) (N : Set W.G.edgeSet) (hD : (W.syndrome N).Nonempty)
    (dE bE dV bV : ℕ → ℝ) (hscE : ScaleSeq dE bE) (hscV : ScaleSeq dV bV)
    (hS26 : CondS26 dV bV)
    (hconvd : ∀ k, 1 ≤ k → dE k + W.wmax ≤ dV k) (hconvb : ∀ k, 1 ≤ k → bV k ≤ bE k - W.wmax)
    (hdiv : Tendsto dE atTop atTop) (ρ : EvKey V → ℕ) (hρ : IsTieRule ρ) :
    (∃ K : ℕ, W.alg1Resid dV bV (W.syndrome N) (K + 1) = ∅) ∧
    W.IsHierarchy (W.syndrome N) dV bV (W.alg1Clusters dV bV (W.syndrome N)) ∧
    W.StopsBeforeMerge ρ (fresh (W.syndrome N))
      (WGraph.procLevelCl (W.alg1Clusters dV bV (W.syndrome N))) ∧
    WGraph.SameDecoding (W.ExecFinal ρ (W.syndrome N) (W.alg1Clusters dV bV (W.syndrome N)))
      (W.GlobalFinal ρ (W.syndrome N)) := by sorry

end ParSparseBlossom
