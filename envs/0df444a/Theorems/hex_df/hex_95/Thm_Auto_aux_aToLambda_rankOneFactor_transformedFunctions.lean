-- Prove2me | Theorems.hex_df.hex_95.Thm_Auto_aux_aToLambda_rankOneFactor_transformedFunctions
-- name    : Auto.aux_aToLambda.rankOneFactor_transformedFunctions
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:12:50.56433+00:00
-- url     : https://prove2.me/theorems/df951814-8dd2-47b4-9343-382958c7fcff
-- title:
--   aux a To Lambda: rank One Factor transformed Functions
-- statement:
--   The aux a To Lambda construction uses the rank One Factor transformed Functions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L356-L367
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L356-L367

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}

theorem Auto.aux_aToLambda.rankOneFactor_transformedFunctions {d : ℕ}
    (phi : SchwartzMap ℝ ℝ)
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ)
    (x : RealVector (d + 1)) (r : ℝ) :
    aux_rankOneFactor (d + 1) (by omega) phi (transformedFunctions f) x r =
      rawTwistedFactor phi f (-x) (r + coordinateSum x) := by sorry
