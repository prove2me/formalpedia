-- Prove2me | Theorems.hex_e4.hex_9b.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_normalCoordinates_measurePreserving
-- name    : MathLeanVanishingHorizonBoundaryReg.Internal.normalCoordinates_measurePreserving
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T16:21:21.462397+00:00
-- url     : https://prove2.me/theorems/e49bf862-970e-5945-a213-fb7a8c22a59c
-- title:
--   Internal: normal Coordinates measure Preserving
-- statement:
--   Euclidean volume is exactly product volume in normal coordinates.
--
--   Source: https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/DomainGeometry.lean#L624-L627
-- source:
--   https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/DomainGeometry.lean#L624-L627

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

theorem MathLeanVanishingHorizonBoundaryReg.Internal.normalCoordinates_measurePreserving {d : ℕ} (n : Ambient d) (hn : ‖n‖ = 1) :
    MeasureTheory.MeasurePreserving (normalCoordinates n hn) volume volume := by sorry
