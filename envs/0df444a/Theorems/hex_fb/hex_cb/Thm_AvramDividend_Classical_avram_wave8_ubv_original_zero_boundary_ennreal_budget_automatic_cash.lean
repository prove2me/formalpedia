-- Prove2me | Theorems.hex_fb.hex_cb.Thm_AvramDividend_Classical_avram_wave8_ubv_original_zero_boundary_ennreal_budget_automatic_cash
-- name    : AvramDividend.Classical.avram_wave8_ubv_original_zero_boundary_ennreal_budget_automatic_cash
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-01T20:45:50.335919+00:00
-- url     : https://prove2.me/theorems/fbcb6219-b5a4-4c38-b572-bc724d09dd19
-- title:
--   Original UBV exact finite-clock ENNReal dividend budget without auxiliary cash or terminal sign premises
-- statement:
--   For the exact source Lévy X, source right-continuous bounded ruin-stopped clock and admissible D, prove zero-boundary terminal sign directly and use the Proved Chat06 cash-integrability-from-Ito budget, the already Proved Chat06 original bounded-random-clock cash finiteness, and the already Proved Chat06 exact source real-to-ENNReal conversion to derive the complete expected double dividendMeasure D discounted reward bound. No explicit hTermNonneg, hCashFinite or hCashI premises remain. The independent same-source Ito identity and integrability of the other stochastic terms remain explicit; no extra cap, origin derivative, local-time vanishing or filtration assumption is inserted, and no underlying controlled Ito-Meyer or Stieltjes integration is repeated.
-- source:
--   Proved wave7 exact original terminal sign 0eb5420e-1c79-4d2e-b7d1-f3030b0bf5e7 and Proved Chat06 bounded cash finiteness e1455beb-b5b2-4e36-afc2-d20336b64128, cash L1 from Ito 1f065cfc-8c6a-4896-a3b2-686c454d6311 and real-to-ENNReal 89e68a17-9cec-4b3e-b6b2-519a9787561c.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_0e.hex_b5.Thm_AvramDividend_Classical_avram_wave7_ubv_original_ito_terminal_piecewise_reward_nonneg
import Theorems.hex_1f.hex_06.Thm_AvramDividend_Classical_avram_wave6_06_original_cash_integrability_and_budget_from_ito
import Theorems.hex_e1.hex_45.Thm_AvramDividend_Classical_avram_wave6_06_original_bounded_clock_stieltjes_cash_ae_finite
import Theorems.hex_89.hex_e6.Thm_AvramDividend_Classical_avram_wave6_06_original_inclusive_random_clock_real_cash_budget_to_ennreal

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_wave8_ubv_original_zero_boundary_ennreal_budget_automatic_cash
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hBV : ¬ X.BoundedVariation)
    (w : ℝ → ℝ) (C : ℝ≥0∞)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      1 ≤ deriv w y)
    (x : ℝ) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (q : ℝ) (hq : 0 < q)
    (τ : Ω → ℝ≥0) (T : ℝ≥0)
    (hτBound : ∀ ω, τ ω ≤ T)
    (hτ : IsStoppingTime 𝓕.rightCont
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (hτruin : ∀ ω, (τ ω : ℝ≥0∞) ≤ ruinTime X x D ω)
    (W Cash Term M G H : Ω → ℝ)
    (hW : ∀ ω, W ω =
      if (τ ω : ℝ≥0∞) < ruinTime X x D ω then
        x + X.X (τ ω) ω - rightLimit D (τ ω) ω
      else riskProcess X x D (τ ω) ω)
    (hCash : ∀ ω, Cash ω =
      (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal)
    (hTerm : ∀ ω, Term ω = Real.exp (-(q * (τ ω : ℝ))) * w (W ω))
    (hTermI : Integrable Term P)
    (hMI : Integrable M P) (hGI : Integrable G P) (hHI : Integrable H P)
    (hMzero : (∫ ω, M ω ∂P) = 0)
    (hGnonpos : ∀ᵐ ω ∂P, G ω ≤ 0)
    (hHnonpos : ∀ᵐ ω ∂P, H ω ≤ 0)
    (hIto : ∀ᵐ ω ∂P,
      Term ω + Cash ω = w x + M ω + G ω + H ω) :
    (∫⁻ ω, ∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω) ∂P) ≤
      ENNReal.ofReal (w x) := by sorry
