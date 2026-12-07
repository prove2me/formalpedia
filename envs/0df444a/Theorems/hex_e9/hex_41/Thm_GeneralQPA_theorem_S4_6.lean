-- Prove2me | Theorems.hex_e9.hex_41.Thm_GeneralQPA_theorem_S4_6
-- name    : GeneralQPA.theorem_S4_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:06.721111+00:00
-- url     : https://prove2.me/theorems/e941ea5a-7d8f-59eb-a718-f26f94b56948
-- title:
--   Theorem S4.6 — Weyl averages equal geometric averages up to $O(e^{-n})$ on $R_\epsilon$
-- statement:
--   Let $q$ be a probability vector with distinct entries, $\gamma$ its path graph (Corollary S4.5), $t=(t_{a,b})\in\mathbb Z_{\ge0}^{D}$, $D=d(d-1)/2$, the path-graph edge variables of a Gelfand–Tsetlin pattern, $r_{a,b}=\min(q_a/q_b,q_b/q_a)$ the edge ratios, $r=\max_{a,b}r_{a,b}$, and $G(r)$ the product geometric law $\Pr(t)=\prod_{a,b}(1-r_{a,b})r_{a,b}^{t_{a,b}}$. Let $\epsilon>0$, $s>0$ with $sr<1$, and $f_n$ with $f_n(t)=O^{(n)}_{d,\epsilon}(s^{\|t\|_1})$. Then, uniformly over $[\varsigma]\vdash_d n$ with $[\bar\varsigma]\in R_\epsilon$,
--
--   $$\langle f_n(t)\rangle_{W(q,[\varsigma])}=\langle f_n(t)\rangle_{G(r)}+O^{(n)}_{d,r,\epsilon}(e^{-n}).$$
--
--   The theorem replaces the Weyl distribution on the admissible domain by an explicit product of geometric distributions, up to an exponentially small error.
--
--   **Formalization Note** $f_n$ may in addition depend on the sector $[\varsigma]$, with the same uniform bound; the geometric average is an infinite sum (tsum) times the normalization.
--
--   Differences from the source:
--   - generalization: f_n : Z^D_{≥0} → R independent of the sector → f_n may depend on the sector [ς] (bound uniform over [ς̄] ∈ R_ϵ); reason: the proof is sector by sector; taking f_n independent of [ς] gives the stated theorem, and the applications (Theorems S4.10–S4.12) use sector-dependent f_n
--   - reading: f_n(t) = O^{(n)}_{d,ϵ}(s^{‖t‖₁}) and the O^{(n)}_{d,r,ϵ}(exp(−n)) conclusion → constants C, N₀ in the hypothesis; ∃ K, κ > 0, N in the conclusion, uniform over the sectors; reason: Section S1 A
--   - reading: q the (reindexed) spectrum with distinct entries; R_ϵ of Eq. (S31) → q a probability vector with distinct entries; R_ϵ with the clause 'ς_d = 0 if some q_i = 0'; reason: the sorted version of q is p, and p_d = 0 iff some q_i = 0
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Theorem S4.6, p. 21 (PDF 37)

import Mathlib
import Definitions.hex_b6.hex_5f.Def_GeneralQPA_PathGraphs

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Theorem S4.6 (Uniform geometric approximation of Weyl averages), PDF 37. Let `q` be a
spectrum with distinct entries, `r = max r_{a,b}`, `s > 0` with `s r < 1`, and `f_n(t)` with
`|f_n(t)| ≤ C s^{‖t‖₁}` for `n ≥ N₀` (constants depending only on `d, ϵ`); then, uniformly over
`[ς] ⊢_d n` with `[ς̄] ∈ R_ϵ`, `⟨f_n(t)⟩_{W(q,[ς])} = ⟨f_n(t)⟩_{G(r)} + O^{(n)}_{d,r,ϵ}(exp(−n))`
(Eq. (S110)). Here `f_n` may also depend on the sector `[ς]` (uniformly). -/
theorem theorem_S4_6 {d : ℕ} (q : Fin d → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (hqinj : Function.Injective q) (ϵ s : ℝ) (hϵ : 0 < ϵ) (hs : 0 < s) (hsr : s * rMax q < 1)
    (f : ℕ → YD d → (Edge d → ℕ) → ℝ) (C : ℝ) (N₀ : ℕ)
    (hf : ∀ n ≥ N₀, ∀ ς ∈ partitionsOf d n, normalized ς n ∈ typicalRegion q ϵ →
      ∀ t, |f n ς t| ≤ C * s ^ tNorm t) :
    ∃ K κ : ℝ, 0 < κ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ ς ∈ partitionsOf d n,
      normalized ς n ∈ typicalRegion q ϵ →
        |weylAvgT q ς (f n ς) - geomAvg q (f n ς)| ≤ K * Real.exp (-κ * n) := by sorry

end GeneralQPA
