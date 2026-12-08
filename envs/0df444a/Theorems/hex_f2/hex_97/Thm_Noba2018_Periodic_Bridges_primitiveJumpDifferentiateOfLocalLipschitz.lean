-- Prove2me | Theorems.hex_f2.hex_97.Thm_Noba2018_Periodic_Bridges_primitiveJumpDifferentiateOfLocalLipschitz
-- name    : Noba2018.Periodic.Bridges.primitiveJumpDifferentiateOfLocalLipschitz
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:38:14.319867+00:00
-- url     : https://prove2.me/theorems/f29763a6-aae7-583e-916e-424362da8c78
-- title:
--   Derivative under the primitive jump integral with no crossing atom
-- statement:
--   Use the dominated Lipschitz derivative theorem and remove only the mark precisely taking the reserve to zero.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
open MeasureTheory Set Filter AvramDividend.Classical
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.primitiveJumpDifferentiateOfLocalLipschitz (μ : Measure ℝ) (U A : ℝ → ℝ)
    (hUm : Measurable U) (hAm : Measurable A)
    (hU : ∀ t ≠ 0, HasDerivAt U (A t) t) (x : ℝ) (hx : 0 < x)
    (hAx : HasDerivAt A (deriv A x) x)
    (hAtom : μ { -x } = 0)
    (S : Set ℝ) (hS : S ∈ 𝓝 x) (B : ℝ → ℝ) (hBI : Integrable B μ)
    (hLip : ∀ᵐ z ∂μ, LipschitzOnWith (Real.nnabs (B z))
      (fun t => SpectrallyNegativeLevy.generatorIntegrand U t z) S)
    (hUjump : Integrable (SpectrallyNegativeLevy.generatorIntegrand U x) μ) :
    Integrable (SpectrallyNegativeLevy.generatorIntegrand A x) μ ∧
    HasDerivAt (fun t => ∫ z, SpectrallyNegativeLevy.generatorIntegrand U t z ∂μ)
      (∫ z, SpectrallyNegativeLevy.generatorIntegrand A x z ∂μ) x := by sorry
