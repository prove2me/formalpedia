-- Prove2me | Theorems.hex_ff.hex_58.Thm_RobustTrust_lemma_8
-- name    : RobustTrust.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:10.474532+00:00
-- url     : https://prove2.me/theorems/ff582add-fda1-5932-9222-4961b918a4d1
-- title:
--   Lemma 8 — a decreasing ratio U₁''/U₂'' orders the cutoffs: b₁ ≤ b₂
-- statement:
--   Let $U_1,U_2$ be twice differentiable and strictly convex on $[0,1]$ with $U_1''/U_2''$ (weakly) decreasing. Then $b_1(\underline\mu,\bar\mu)\le b_2(\underline\mu,\bar\mu)$ for all $0\le\underline\mu\le\bar\mu\le1$, where $b_i$ is (7) for $U_i$.
--
--   Differences from the source:
--   - reading: Definition 4 / Lemma 8: U₁''(μ)/U₂''(μ) 'is decreasing' → U₁''(y) U₂''(x) ≤ U₁''(x) U₂''(y) for 0 ≤ x ≤ y ≤ 1 (IsLessInfoSensitive); reason: weakly decreasing, in the cross-multiplied likelihood-ratio form that the proof of Lemma 8 uses; identical to a decreasing ratio where U₂'' > 0 and meaningful where U₂'' vanishes
--   - reading: b(μ̲, μ̄) of (7), 0/0 at μ̲ = μ̄ → cutoffB V lo hi with value lo at lo = hi; reason: continuous extension b(μ, μ) = μ used by the paper at the diagonal (Appendix A.7, p. 64)
--   - encoding: twice differentiable on [0, 1] → U and its derivative within [0, 1] differentiable on [0, 1]; U'' = derivative within [0, 1]; reason: one-sided derivatives at the endpoints
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Lemma 8, p. 65 (PDF 66)

import Mathlib
import Definitions.hex_17.hex_45.Def_RobustTrust_Binary
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

/-- Lemma 8 (arXiv:2602.09490v3, Lemma 8, p. 65 (PDF 66)). Let `U₁, U₂` be twice differentiable
and strictly convex on `[0, 1]`, and assume that the ratio `U₁''(μ)/U₂''(μ)` is decreasing. Then,
with `b_i` defined for each `U_i` by (7), `b₁(μ̲, μ̄) ≤ b₂(μ̲, μ̄)` for all `μ̲ ≤ μ̄` in `[0, 1]`.

**Formalization Note.** Derivatives are taken within `[0, 1]`. "Decreasing ratio" is the
cross-multiplied (likelihood-ratio) form `IsLessInfoSensitive` (weakly decreasing where
`U₂'' > 0`, and meaningful where `U₂''` vanishes). At `μ̲ = μ̄`, `b(μ, μ) = μ` (the continuous
extension of (7), Appendix A.7). -/
theorem lemma_8 (U₁ U₂ : ℝ → ℝ)
    (hd₁ : DifferentiableOn ℝ U₁ (Icc 0 1)) (hdd₁ : DifferentiableOn ℝ (derivWithin U₁ (Icc 0 1)) (Icc 0 1))
    (hd₂ : DifferentiableOn ℝ U₂ (Icc 0 1)) (hdd₂ : DifferentiableOn ℝ (derivWithin U₂ (Icc 0 1)) (Icc 0 1))
    (hc₁ : StrictConvexOn ℝ (Icc 0 1) U₁) (hc₂ : StrictConvexOn ℝ (Icc 0 1) U₂)
    (hdec : IsLessInfoSensitive (secondDeriv U₁) (secondDeriv U₂))
    (lo hi : ℝ) (hlo : 0 ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ 1) :
    cutoffB (secondDeriv U₁) lo hi ≤ cutoffB (secondDeriv U₂) lo hi := by sorry

end RobustTrust
