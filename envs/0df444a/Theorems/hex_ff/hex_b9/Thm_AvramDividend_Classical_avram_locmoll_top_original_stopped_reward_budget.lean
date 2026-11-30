-- Prove2me | Theorems.hex_ff.hex_b9.Thm_AvramDividend_Classical_avram_locmoll_top_original_stopped_reward_budget
-- name    : AvramDividend.Classical.avram_locmoll_top_original_stopped_reward_budget
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:38:10.802135+00:00
-- url     : https://prove2.me/theorems/ffb9e05f-5c32-5ad6-b253-5a64a4f391a6
-- title:
--   Original infinite-cap bounded stopped reward HJB upper bound for unbounded variation
-- statement:
--   For any bounded stopping clock no later than original ruin, the expected discounted terminal candidate value and dividends are bounded by the initial HJB candidate in the infinite-cap unbounded-variation case. This includes positive payoff at zero reserve and uses no finite-activity or Gaussian-driver assumptions.
-- source:
--   Supporting 86a88792-93f3-4f00-b45d-6c5293c328a5; buffered stopped strategy, smooth band budget 78e8efc6-0a31-4c9b-8a86-d9b4beb1f60a.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_top_original_stopped_reward_budget
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y})
    (hw_gen : ∀ y : ℝ, 0 < y →
      X.GeneratorIntegrable w y ∧ X.generator w y - q*w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 < x)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x ⊤ D)
    (hjump : ∀ ω (t : ℝ≥0), (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (H : ℝ≥0) (τ : Ω → ℝ≥0) (hτle : ∀ ω, τ ω ≤ H)
    (hτruin : ∀ ω, (τ ω : ℝ≥0∞) ≤ ruinTime X x D ω)
    (hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0))) :
    let F : Ω → ℝ := fun ω => Real.exp (-(q*(τ ω : ℝ))) *
      w (if τ ω = 0 ∨ (τ ω : ℝ≥0∞) < ruinTime X x D ω then
        x+X.X (τ ω) ω-rightLimit D (τ ω) ω
        else riskProcess X x D (τ ω) ω) +
      (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure D ω)).toReal
    (∫⁻ ω, ENNReal.ofReal (F ω) ∂P) ≤ ENNReal.ofReal (w x) := by sorry
