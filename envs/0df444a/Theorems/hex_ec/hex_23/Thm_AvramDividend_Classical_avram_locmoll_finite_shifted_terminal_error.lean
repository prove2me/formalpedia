-- Prove2me | Theorems.hex_ec.hex_23.Thm_AvramDividend_Classical_avram_locmoll_finite_shifted_terminal_error
-- name    : AvramDividend.Classical.avram_locmoll_finite_shifted_terminal_error
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:25:13.786373+00:00
-- url     : https://prove2.me/theorems/ec23a0a8-5328-5fae-a7e7-e5c770650d68
-- title:
--   Buffered frozen terminal reward comparison with a uniform clipping error
-- statement:
--   The original stopped reward at a book reserve bounded by c is bounded by the capital-buffered frozen reward plus a nonnegative uniform approximation error. The original terminal dividend atom is absorbed by the original secant inequality, and discounting cannot increase the approximation error.
-- source:
--   Generalisation of 193ca4d8-ece0-52aa-9a4b-4017fa43e9c9.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_finite_shifted_terminal_error
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (Y : SpectrallyNegativeLevy P 𝓕.rightCont) (hYX : Y.X = X.X)
    (x e q : ℝ) (hq : 0 ≤ q) (w g : ℝ → ℝ)
    (c η : ℝ) (hη : 0 ≤ η)
    (hg : ∀ y ≤ c, w y ≤ g (y+e)+η)
    (D E : ℝ≥0 → Ω → ℝ)
    (hD : IsAdmissibleLe X x ⊤ D) (hE : IsAdmissibleLe Y (x+e) ⊤ E)
    (τ : Ω → ℝ≥0)
    (hcap : ∀ ω, riskProcess X x D (τ ω) ω ≤ c)
    (hτ : ∀ ω, (τ ω : ℝ≥0∞) ≤ ruinTime X x D ω)
    (hτY : ∀ ω, (τ ω : ℝ≥0∞) ≤ ruinTime Y (x+e) E ω)
    (hEq : ∀ ω t, t ≤ τ ω → E t ω = D t ω)
    (hR : ∀ ω, rightLimit E (τ ω) ω = E (τ ω) ω)
    (hMeasure : ∀ ω, (dividendMeasure E ω).restrict (Ico 0 (τ ω : ℝ)) =
      (dividendMeasure D ω).restrict (Ico 0 (τ ω : ℝ)))
    (hjump : ∀ ω (t : ℝ≥0), (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω))) :
    ∀ ω, Real.exp (-(q*(τ ω : ℝ))) *
      w (if τ ω = 0 ∨ (τ ω : ℝ≥0∞) < ruinTime X x D ω then
        x+X.X (τ ω) ω-rightLimit D (τ ω) ω
        else riskProcess X x D (τ ω) ω) +
      (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure D ω)).toReal ≤
      Real.exp (-(q*(τ ω : ℝ))) *
        g (if τ ω = 0 ∨ (τ ω : ℝ≥0∞) < ruinTime Y (x+e) E ω then
          x+e+Y.X (τ ω) ω-rightLimit E (τ ω) ω
          else riskProcess Y (x+e) E (τ ω) ω) +
      (∫⁻ t in paymentTimes (ruinTime Y (x+e) E ω) ∩ Iic (τ ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure E ω)).toReal + η := by sorry
