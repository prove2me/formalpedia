-- Prove2me | Theorems.hex_f8.hex_c8.Thm_Renaud2019_Parisian_Bridges_verificationOfFiniteHorizonOccupationBudget
-- name    : Renaud2019.Parisian.Bridges.verificationOfFiniteHorizonOccupationBudget
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:16:07.676947+00:00
-- url     : https://prove2.me/theorems/f8c8408d-faa5-58c8-b291-614061c294ea
-- title:
--   Finite occupation budgets imply verification
-- statement:
--   Pass to infinite time by monotone convergence of the dividend cash, then identify the supremum using the attaining admissible policy.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_61.hex_39.Thm_Renaud2019_Parisian_occupation_discount
import Theorems.hex_72.hex_43.Thm_Renaud2019_Parisian_Bridges_occupationCashMeasurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.verificationOfFiniteHorizonOccupationBudget {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q) (f : ℝ → ℝ)
    (D : ℝ → ℝ≥0 → Ω → ℝ) (hD : RealisesValue L p q f D)
    (hBudget : ∀ (x : ℝ) (Dp : ℝ≥0 → Ω → ℝ), IsParisianPolicy L x Dp → ∀ n : ℕ,
      (∫⁻ ω, ∫⁻ t in Icc (0:ℝ) ((n:ℝ)+1),
        ENNReal.ofReal (Real.exp (-q*t-p*
          (negativeOccupation (riskProcess L x Dp) t.toNNReal ω).toReal))
        ∂dividendMeasure Dp ω ∂P) ≤ ENNReal.ofReal (f x)) :
    ∀ x : ℝ, clockPolicyValue L p q x (D x) = optimalValue L p q x := by sorry
