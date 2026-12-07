-- Prove2me | Theorems.hex_f9.hex_72.Thm_Kyprianou_Ch10_Exercise103Repair_exercise_10_3_extended_logarithmic_moment
-- name    : Kyprianou.Ch10.Exercise103Repair.exercise_10_3_extended_logarithmic_moment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T02:07:33.553237+00:00
-- url     : https://prove2.me/theorems/f972263b-1a42-57bb-9d21-873835e35cfc
-- title:
--   The extended logarithmic moment identity and local reciprocal criterion
-- statement:
--   Use nonnegative extended integrals for the scaled jump kernel and identify the same finite logarithmic-moment threshold on both sides.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (FiniteXLogX)

theorem Kyprianou.Ch10.Exercise103Repair.exercise_10_3_extended_logarithmic_moment (T : Mechanism.Parameters) (hk : T.killing = 0)
    (ρ : ℝ) (hr : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (hp : 0 < ρ) :
    (∀ θ : Time,
      (∫⁻ s in Ioc (0 : ℝ) (θ : ℝ),
        ENNReal.ofReal ((Mechanism.psi T s.toNNReal - ρ*s)/s^2) ∂volume) =
        ENNReal.ofReal ((T.gaussianVariance : ℝ)*(θ : ℝ)/2) +
          ∫⁻ z : Time, (z : Mass) * ENNReal.ofReal
            (∫ r in Ioc (0 : ℝ) ((θ : ℝ)*(z : ℝ)),
              (Real.exp (-r) - 1 + r) / r^2 ∂volume) ∂T.jumps) ∧
    (FiniteXLogX T ↔ ∃ ε : Time, 0 < ε ∧
      (∫⁻ s in Ioc (0 : ℝ) (ε : ℝ),
        ENNReal.ofReal (1/(ρ*s) - 1/Mechanism.psi T s.toNNReal) ∂volume) < ⊤) := by sorry
