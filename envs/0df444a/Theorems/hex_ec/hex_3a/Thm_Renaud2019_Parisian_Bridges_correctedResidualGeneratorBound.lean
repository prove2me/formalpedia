-- Prove2me | Theorems.hex_ec.hex_3a.Thm_Renaud2019_Parisian_Bridges_correctedResidualGeneratorBound
-- name    : Renaud2019.Parisian.Bridges.correctedResidualGeneratorBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:48:41.138637+00:00
-- url     : https://prove2.me/theorems/ec3a3b86-2f86-56cf-96f2-0bd1774d2cb0
-- title:
--   Pure-jump residual bounded by the generator and fixed moments
-- statement:
--   A bounded compact cutoff agreeing with the test at a state and its small negative jump destinations yields a bound on the corrected small-jump residual by the actual generator plus absolute drift, large-mark intensity and the small-mark second moment.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_10.hex_f6.Thm_AvramDividend_Classical_levyWeight_integrable
import Theorems.hex_30.hex_de.Thm_AvramDividend_Classical_levy_large_negative_jump_unit_integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.correctedResidualGeneratorBound {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hσ : L.σ = 0) (f w : ℝ → ℝ) (u : ℝ)
    (hf : ∀ z ∈ Ioo (-1 : ℝ) 0, f (u+z) = w (u+z))
    (hfu : f u = w u) (hdu : deriv f u = deriv w u)
    (hLip : |deriv w u| ≤ 1) (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 1)
    (hI : L.GeneratorIntegrable w u) :
    (∫ z in Ioo (-1 : ℝ) 0, f (u+z)-f u-deriv f u*z+z^2 ∂L.ν) ≤
      L.generator w u + |L.c| +
      (∫ z in Iic (-1 : ℝ), (1 : ℝ) ∂L.ν) +
      (∫ z in Ioo (-1 : ℝ) 0, z^2 ∂L.ν) := by sorry
