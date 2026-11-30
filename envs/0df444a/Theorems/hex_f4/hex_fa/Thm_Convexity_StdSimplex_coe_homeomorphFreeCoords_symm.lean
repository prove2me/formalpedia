-- Prove2me | Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
-- name    : Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:09:46.180608+00:00
-- url     : https://prove2.me/theorems/f4fabad7-27d7-4a67-9fa5-c298b8ab8618
-- title:
--   Std Simplex: coe homeomorph Free Coords symm
-- statement:
--   The Std Simplex construction uses the coe homeomorph Free Coords symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/CoordinateRealization.lean#L138-L140
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/CoordinateRealization.lean#L138-L140

module
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Definitions.hex_33.hex_14.Def_StdSimplexMeasure_Aggregation
public import Definitions.hex_83.hex_fe.Def_StdSimplexMeasure_Coordinates
public import Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable {ι : Type*} [Fintype ι]
variable {R : Type*}
open scoped Classical
open Convexity Convexity.StdSimplex

theorem Convexity.StdSimplex.coe_homeomorphFreeCoords_symm (i : ι) (s : StdSimplex ℝ ι) :
    ((homeomorphFreeCoords i).symm s : {j : ι // j ≠ i} → ℝ) =
      stdSimplexCoordProj i (coordinates s) := by sorry

attribute [defeq] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
