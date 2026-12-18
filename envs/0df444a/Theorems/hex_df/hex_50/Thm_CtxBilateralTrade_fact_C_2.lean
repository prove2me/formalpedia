-- Prove2me | Theorems.hex_df.hex_50.Thm_CtxBilateralTrade_fact_C_2
-- name    : CtxBilateralTrade.fact_C_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:27:26.233689+00:00
-- url     : https://prove2.me/theorems/df50ef16-8c99-5e52-b9e6-fb3dee59bbdf
-- title:
--   Fact C.2 — volume of a cone is (ℓ/d) times the base area
-- statement:
--   Let $d=n+1\ge1$, let $f:\mathbb R^{n}\to\mathbb R^{d}$ be an affine isometry (its range is an affine hyperplane $P$), $\Psi\subseteq\mathbb R^n$ convex, and $q\in\mathbb R^d$ at Euclidean distance $\ell$ from $P$. Then the cone $\Gamma=\mathrm{conv}(\{q\}\cup f(\Psi))$ has $\mathrm{Vol}_d(\Gamma)=\frac{\ell}{d}\,\mathrm{Vol}_{d-1}(\Psi)$.
--
--   Differences from the source:
--   - encoding: the (d−1)-dimensional volume of a base Ψ_{d−1} lying in a hyperplane, and the distance of the apex to the subspace supporting the base → the base is f '' Ψ for an affine isometry f : ℝ^{d−1} → ℝ^d, its (d−1)-volume is the Lebesgue measure of Ψ ⊆ ℝ^{d−1}, and ℓ = infDist q (range f); d is written n + 1; reason: an isometric parametrization of the hyperplane carries (d−1)-dimensional Lebesgue measure; Mathlib's unnormalized Hausdorff measure μH[d−1] on EuclideanSpace is not Lebesgue measure for d − 1 ≥ 2
--   - generalization: a (d−1)-dimensional convex base → any convex Ψ ⊆ ℝ^{d−1} (possibly lower-dimensional or unbounded); reason: both sides vanish or are infinite together in the extra cases; the source's bases are among the Lean ones
--   - encoding: volumes Vol(·) in ℝ → Lebesgue (outer) measure `MeasureTheory.volume` valued in ℝ≥0∞, constants via `ENNReal.ofReal`; reason: Lean convention; on the bounded sets of the source the values are finite and equal
-- source:
--   Cosson, Fusco, Gupta, Leonardi, Paes Leme and Russo, Contextual Online Bilateral Trade, arXiv:2602.12903v1, Fact C.2, p. 27 (PDF p. 28)

import Definitions.hex_c9.hex_c9.Def_CtxBilateralTrade_Geom_steiner

open scoped RealInnerProductSpace Pointwise

namespace CtxBilateralTrade

/-- arXiv:2602.12903v1, Fact C.2, p. 27: the volume of the cone `conv(Ψ ∪ {q})` in `ℝ^d`
(`d = n + 1`) over a convex base `Ψ` lying in a hyperplane, with apex `q` at distance `ℓ` from
that hyperplane, is `(ℓ/d) · Vol_{d-1}(Ψ)`. The hyperplane is the range of an affine isometry
`f : ℝ^{d-1} → ℝ^d`, the base is `f '' Ψ`, and `Vol_{d-1}` is the Lebesgue measure of `Ψ ⊆ ℝ^{d-1}`. -/
theorem fact_C_2 (n : ℕ) (f : Euc n →ᵃⁱ[ℝ] Euc (n + 1)) (Ψ : Set (Euc n))
    (hΨ : Convex ℝ Ψ) (q : Euc (n + 1)) (ℓ : ℝ)
    (hℓ : Metric.infDist q (Set.range f) = ℓ) :
    MeasureTheory.volume (convexHull ℝ (insert q (f '' Ψ))) =
      ENNReal.ofReal (ℓ / ((n : ℝ) + 1)) * MeasureTheory.volume Ψ := by sorry

end CtxBilateralTrade
