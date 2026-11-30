-- Prove2me | Theorems.hex_ea.hex_89.Thm_Malliavin_norm_truncCoord_le_norm
-- name    : Malliavin.norm_truncCoord_le_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T11:19:23.75989+00:00
-- url     : https://prove2.me/theorems/ea89496b-a168-46e1-a1c7-247c70a62f25
-- title:
--   Malliavin: norm trunc Coord le norm
-- statement:
--   The Malliavin construction uses the norm trunc Coord le norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/savarin/lean-malliavin/blob/a1a6ccc6eedbdf15fc3aebf9146d1fddfa0c8272/Malliavin/CylindricalGrowth.lean#L63-L68
-- source:
--   https://github.com/savarin/lean-malliavin/blob/a1a6ccc6eedbdf15fc3aebf9146d1fddfa0c8272/Malliavin/CylindricalGrowth.lean#L63-L68

import Definitions.hex_80.hex_aa.Def_Malliavin_DualDerivative
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Definitions.hex_ac.hex_88.Def_Malliavin_CylindricalGrowth
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace
open Malliavin
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem Malliavin.norm_truncCoord_le_norm (m : ℕ) {n : ℕ} (L : Fin n → StrongDual ℝ W) (x : W) :
    ‖truncCoord m L x‖ ≤ ‖fun i ↦ L i x‖ := by sorry
