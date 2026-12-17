-- Prove2me | Theorems.hex_ec.hex_41.Thm_TargetingNoTransfers_lemma_15
-- name    : TargetingNoTransfers.lemma_15
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:02:16.808006+00:00
-- url     : https://prove2.me/theorems/ec412749-81cc-5f01-8f20-624cef4ab7b9
-- title:
--   Lemma 15 — repair lemma: a convex utility violating (R) by δ is within Cδ of one satisfying (R)
-- statement:
--   Let $N\ge2$. There is a constant $C<\infty$ such that for every $\bar U\in K$ (continuous, nonnegative, convex on $\Gamma$) and every $\delta\ge0$: if $B_i\bar U\le\delta$ on $R_i$ for every $i$, then there is $U\in\mathcal U$ with $\sup_{\theta\in\Gamma}|\bar U(\theta)-U(\theta)|\le C\delta$.
--
--   Differences from the source:
--   - encoding: points and allocations in R^N, goods 1,…,N, m and σ the (N−1)- and (N−2)-dimensional Lebesgue/Hausdorff measures → EuclideanSpace ℝ (Fin N), goods Fin N, m and σ the normalized Hausdorff measures (ω_d/2^d)·μH[d]; reason: Hausdorff measure needs the Euclidean metric; the normalization makes μH[d] the d-dimensional surface measure
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Lemma 15, p. 71

import Mathlib
import Definitions.hex_16.hex_81.Def_TargetingNoTransfers_UtilitySpace

open MeasureTheory

namespace TargetingNoTransfers

/-- **Lemma 15** (Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7, Lemma 15, p. 71). There exists `C < ∞` such that: if `Ū ∈ K`, `δ ≥ 0` and
`B_i Ū ≤ δ` on `R_i` for every `i`, then there is `U ∈ 𝒰` with `‖Ū − U‖_∞ ≤ Cδ`.

**Formalization Note.** `C` is chosen after `N` and before `Ū` and `δ` (the paper's proof gives
`C = N(N − 1)`). `‖·‖_∞` is the supremum over `Γ`. No primitives are involved.
-/
theorem lemma_15 {N : ℕ} (hN : 2 ≤ N) :
    ∃ C : ℝ, ∀ Ubar : Pt N → ℝ, InK Ubar → ∀ δ : ℝ, 0 ≤ δ →
      (∀ i, ∀ p ∈ Rset i, Bop i Ubar p ≤ δ) →
        ∃ U : Pt N → ℝ, InUcal U ∧ ∀ θ ∈ simplex N, |Ubar θ - U θ| ≤ C * δ := by sorry

end TargetingNoTransfers
