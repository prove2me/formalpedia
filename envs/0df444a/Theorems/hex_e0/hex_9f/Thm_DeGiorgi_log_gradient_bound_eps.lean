-- Prove2me | Theorems.hex_e0.hex_9f.Thm_DeGiorgi_log_gradient_bound_eps
-- name    : DeGiorgi.log_gradient_bound_eps
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:26:41.857155+00:00
-- url     : https://prove2.me/theorems/e09fbd61-331e-55a3-8def-5c30975c2f1e
-- title:
--   De Giorgi: log gradient bound eps
-- statement:
--   Regularized logarithmic gradient bound: for fixed `ε > 0`,
--   `∫_Ω φ²|∇u|²/(u+ε)² ≤ 4Λ ∫_Ω |∇φ|²`.
--
--   This is the ε-level estimate that feeds into `log_gradient_bound_of_supersolution`
--   via `ε → 0`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/LogGradient.lean#L961-L1149
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/LogGradient.lean#L961-L1149

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Definitions.hex_9e.hex_77.Def_DeGiorgi_Crossover_LocalIntegrability
import Definitions.hex_ee.hex_1b.Def_DeGiorgi_Oscillation
import Definitions.hex_86.hex_39.Def_DeGiorgi_SobolevChainRule
import Definitions.hex_30.hex_6c.Def_DeGiorgi_UnitBallApproximation
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Definitions.hex_c9.hex_ad.Def_DeGiorgi_Supersolutions
import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)

theorem DeGiorgi.log_gradient_bound_eps
    {Ω : Set E} (hΩ : IsOpen Ω)
    (A : EllipticCoeff d Ω)
    {u : E → ℝ}
    (hu_pos : ∀ x ∈ Ω, 0 < u x)
    (hsuper : IsSupersolution A u)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_cs : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω)
    (hw_u : MemW1pWitness 2 u Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x in Ω, φ x ^ 2 * ‖hw_u.weakGrad x‖ ^ 2 / (u x + ε) ^ 2 ≤
      4 * A.Λ / A.lam * ∫ x in Ω, ‖fderiv ℝ φ x‖ ^ 2 := by sorry
