-- Prove2me | Theorems.hex_de.hex_72.Thm_Auto_aux_aToLambda_transformedFunctions_eLpNorm
-- name    : Auto.aux_aToLambda.transformedFunctions_eLpNorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:37:49.558519+00:00
-- url     : https://prove2.me/theorems/de726544-83bd-584f-a3fb-6c9c6c8ae19d
-- title:
--   aux a To Lambda: transformed Functions e Lp Norm
-- statement:
--   The aux a To Lambda construction uses the transformed Functions e Lp Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L177-L184
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L177-L184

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

theorem Auto.aux_aToLambda.transformedFunctions_eLpNorm {d : ℕ}
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ)
    (i : Fin (d + 1)) (p : ℝ≥0∞) :
    eLpNorm (transformedFunctions f i) p volume = eLpNorm (f i) p volume := by sorry
