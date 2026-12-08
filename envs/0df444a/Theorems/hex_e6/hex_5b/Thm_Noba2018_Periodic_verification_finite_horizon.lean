-- Prove2me | Theorems.hex_e6.hex_5b.Thm_Noba2018_Periodic_verification_finite_horizon
-- name    : Noba2018.Periodic.verification_finite_horizon
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:50:53.743164+00:00
-- url     : https://prove2.me/theorems/e65bba84-0767-59df-bf1e-ad30db7a6cd2
-- title:
--   Support: finite-horizon stochastic verification inequality
-- statement:
--   Under the verification hypotheses, at each finite horizon the expected cumulative discounted payments through that horizon and ruin, plus the discounted nonnegative continuation candidate on paths still alive, is bounded by the initial candidate value for every admissible policy.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; Lemma 5.1, supporting localised verification.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem verification_finite_horizon {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (f : ℝ → ℝ) (a : ℝ → ℕ → Ω → ℝ)
    (hzero : ∀ x < 0, f x = 0)
    (hnonneg : ∀ x, 0 ≤ f x) (hcont : ContinuousOn f (Ici 0))
    (hsmooth : KLP2012.SufficientlySmooth L f)
    (hatt : ∀ x ≥ 0, IsPolicy L x T (a x) ∧
      policyValue L q x T (a x) = ENNReal.ofReal (f x))
    (hgen : ∀ x > 0, L.GeneratorIntegrable f x ∧
      discountedGenerator L q f x+r*intervention f x ≤ 0) :
    ∀ x ≥ 0, ∀ a' : ℕ → Ω → ℝ, IsPolicy L x T a' →
      ∀ t : ℝ≥0,
        (∫⁻ ω, (∑' n, if T n ω ≤ t ∧
          (T n ω : ℝ≥0∞) ≤ ruin L x T a' ω then
          ENNReal.ofReal (Real.exp (-q*(T n ω : ℝ))*a' n ω) else 0) +
          (if (t : ℝ≥0∞) < ruin L x T a' ω then
            ENNReal.ofReal (Real.exp (-q*(t : ℝ))*f (reserve L x T a' t ω))
           else 0) ∂P) ≤ ENNReal.ofReal (f x) := by
  sorry

end Noba2018.Periodic
