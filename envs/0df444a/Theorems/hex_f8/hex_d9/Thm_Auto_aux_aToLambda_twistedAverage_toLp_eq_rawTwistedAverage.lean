-- Prove2me | Theorems.hex_f8.hex_d9.Thm_Auto_aux_aToLambda_twistedAverage_toLp_eq_rawTwistedAverage
-- name    : Auto.aux_aToLambda.twistedAverage_toLp_eq_rawTwistedAverage
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:15:24.311138+00:00
-- url     : https://prove2.me/theorems/f8d9346c-0440-5112-bbfc-d99fcfd1105c
-- title:
--   aux a To Lambda: twisted Average to Lp eq raw Twisted Average
-- statement:
--   The aux a To Lambda construction uses the twisted Average to Lp eq raw Twisted Average property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L577-L586
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L577-L586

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

theorem Auto.aux_aToLambda.twistedAverage_toLp_eq_rawTwistedAverage {d : ℕ}
    (phi : SchwartzMap ℝ ℝ)
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ)
    (x : RealVector (d + 1)) :
    twistedAverage phi (fun i z => f i z) (WithLp.toLp 2 x) =
      rawTwistedAverage phi f x := by sorry
