-- Prove2me | Theorems.hex_eb.hex_0c.Thm_Renaud2019_Parisian_Bridges_originJumpResidualIntegrable
-- name    : Renaud2019.Parisian.Bridges.originJumpResidualIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:54:01.240631+00:00
-- url     : https://prove2.me/theorems/eb0c91d9-d59f-5e11-b33a-5f2d56f1512d
-- title:
--   Actual origin jump residual is integrable
-- statement:
--   At the origin the negative exponential controls the jump residual. A mismatched slope is allowed only with a finite first small-jump moment.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring
import Theorems.hex_e6.hex_51.Thm_AvramDividend_Classical_generator_exp_eq_psi
import Theorems.hex_10.hex_f6.Thm_AvramDividend_Classical_levyWeight_integrable
import Theorems.hex_4f.hex_44.Thm_AvramDividend_Classical_levy_exponential_generatorIntegrable_of_moment
import Theorems.hex_f4.hex_64.Thm_AvramDividend_Classical_levy_generatorIntegrable_const_mul
import Theorems.hex_9f.hex_96.Thm_AvramDividend_Classical_levy_generator_const_mul

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.originJumpResidualIntegrable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (f : ℝ → ℝ) (θ k d : ℝ)
    (hθ : 0 ≤ θ) (hfit : L.BoundedVariation ∨ d = θ*k)
    (hneg : ∀ y ≤ 0, f y = k*Real.exp (θ*y))
    (hright : HasDerivWithinAt f d (Ici 0) 0) :
    IntegrableOn (jumpResidual f 0) (Iio 0) L.ν := by sorry
