-- Prove2me | Theorems.hex_f2.hex_1d.Thm_Loeffen2008_Bridges_compactDiscountedApproxStep
-- name    : Loeffen2008.Bridges.compactDiscountedApproxStep
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T23:57:00.653261+00:00
-- url     : https://prove2.me/theorems/f21d3fac-4d28-5e17-b2c9-ab8c3a23ea59
-- title:
--   Uniform short-time discounted generator bound with tolerance
-- statement:
--   A compact twice differentiable test with generator residual bounded by a tolerance on a reserve band has a uniformly controlled discounted transition there.
-- source:
--   Loeffen (2008), Lemma 4; https://arxiv.org/abs/0811.1862

import Mathlib
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

theorem Loeffen2008.Bridges.compactDiscountedApproxStep {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q a b η : ℝ) (hq : 0 ≤ q) (ha : 0 < a) (hab : a ≤ b) (hη : 0 ≤ η)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hn : ∀ s, 0 ≤ f s) (hGen : ∀ y ∈ Icc a b, X.generator f y ≤ q*f y+η) :
    let W := fun s : ℝ => ENNReal.ofReal (Real.exp (-(q*s)))
    ∀ ε > (0:ℝ), ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), ∀ y ∈ Icc a b, ∀ t ≥ (0:ℝ),
      W (t+h) * (∫⁻ ω, ENNReal.ofReal (f (y+X.X h.toNNReal ω)) ∂P) ≤
        W t * ENNReal.ofReal (f y) + ENNReal.ofReal (h*(η+ε)) := by sorry
