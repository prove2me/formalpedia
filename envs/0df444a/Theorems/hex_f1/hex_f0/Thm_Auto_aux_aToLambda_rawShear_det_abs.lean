-- Prove2me | Theorems.hex_f1.hex_f0.Thm_Auto_aux_aToLambda_rawShear_det_abs
-- name    : Auto.aux_aToLambda.rawShear_det_abs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:05:55.453955+00:00
-- url     : https://prove2.me/theorems/f1f0b36a-46c4-5059-b8f0-3618aa938e03
-- title:
--   aux a To Lambda: raw Shear det abs
-- statement:
--   The aux a To Lambda construction uses the raw Shear det abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L94-L99
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L94-L99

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

theorem Auto.aux_aToLambda.rawShear_det_abs (i : Fin n) :
    |LinearMap.det (rawShearLinearEquiv i).toLinearMap| = 1 := by sorry
