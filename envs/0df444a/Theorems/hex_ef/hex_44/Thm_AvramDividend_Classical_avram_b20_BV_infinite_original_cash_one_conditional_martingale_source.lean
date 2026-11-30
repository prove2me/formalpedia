-- Prove2me | Theorems.hex_ef.hex_44.Thm_AvramDividend_Classical_avram_b20_BV_infinite_original_cash_one_conditional_martingale_source
-- name    : AvramDividend.Classical.avram_b20_BV_infinite_original_cash_one_conditional_martingale_source
-- status  : Open
-- author  : @WillR
-- created : 2026-11-12T08:59:16.523392+00:00
-- url     : https://prove2.me/theorems/ef449c76-ec38-489f-abf7-7b2d2c9c1ec9
-- title:
--   Original BV infinite-activity stopped cash physical F0-centred gain majorant
-- statement:
--   On the original space and original right-continuous filtration construct, for each stopped inner-horizon reward, one integrable actual process gain whose conditional expectation at time zero vanishes and whose pathwise sum with w(x) dominates the exact original stopped dividend cash plus full-horizon survival terminal. No surrogate process or arbitrary conditional expectation assumption. Retains Stieltjes cash, origin rightpayment and ruin clipping.
-- source:
--   Physical source for original initial conditional HJB cash sign 2a5585a7. Together with independently proved physical finite-horizon cash and terminal L1 and the Proved two-centred-noises conditional expectation lemma 77a95b9b, this suffices. The remaining theorem requires the actual original Ito-Meyer compensation gain.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open Classical MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem AvramDividend.Classical.avram_b20_BV_infinite_original_cash_one_conditional_martingale_source
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
        w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (T : ℝ) (hT : 0 < T)
    (hInfinite : ¬ X.ν (Iio (0 : ℝ)) < ⊤) :
    let δ : ℕ → ℝ := fun n => T / ((n : ℝ) + 2)
    let S : ℝ≥0 := ⟨T, le_of_lt hT⟩
    let F : ℕ → Ω → ℝ := fun n ω =>
      (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio (T - δ n),
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal +
      (if (S : ℝ≥0∞) < ruinTime X x D ω then
        Real.exp (-(q * T)) * w (riskProcess X x D S ω) else 0)
    ∀ n : ℕ, ∃ M : Ω → ℝ,
      Integrable M P ∧
      (P[M | 𝓕.rightCont 0] =ᵐ[P] (fun _ => (0 : ℝ))) ∧
      (∀ᵐ ω ∂P, F n ω ≤ w x + M ω) := by sorry
