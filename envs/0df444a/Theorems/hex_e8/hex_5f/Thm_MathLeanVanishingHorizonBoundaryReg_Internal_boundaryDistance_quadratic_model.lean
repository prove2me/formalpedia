-- Prove2me | Theorems.hex_e8.hex_5f.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_boundaryDistance_quadratic_model
-- name    : MathLeanVanishingHorizonBoundaryReg.Internal.boundaryDistance_quadratic_model
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T16:21:05.751664+00:00
-- url     : https://prove2.me/theorems/e85faadd-b3e1-5264-80b7-78dca4aab062
-- title:
--   Internal: boundary Distance quadratic model
-- statement:
--   In the uniform tubular neighborhood supplied by the two-sided ball condition, boundary
--   distance has a uniform quadratic error from its supporting normal coordinate.
--
--   Source: https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/DomainGeometry.lean#L296-L516
-- source:
--   https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/DomainGeometry.lean#L296-L516

import Definitions.hex_59.hex_f9.Def_MathLeanVanishingHorizonBoundaryReg_Interface_Definitions
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Definitions.hex_d0.hex_9d.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_DomainGeometry
set_option autoImplicit true
open Metric MeasureTheory Set Topology
open scoped InnerProductSpace
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal
set_option maxHeartbeats 500000

theorem MathLeanVanishingHorizonBoundaryReg.Internal.boundaryDistance_quadratic_model {d : ℕ} {params : OperatorParameters d}
    (problem : BoundaryProblem params) :
    ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ 0 < C ∧
      ∀ x ∈ problem.domain, boundaryDistance problem x < ρ₀ →
        ∃ z ∈ frontier problem.domain, ∃ n : Ambient d, ‖n‖ = 1 ∧
          dist x z = boundaryDistance problem x ∧
          ∀ y ∈ problem.domain ∩ ball x ρ₀,
            |domainBoundaryDistance problem.domain y - positiveNormalPart n (y - z)| ≤
              C * ‖y - x‖ ^ 2 := by sorry
