-- Prove2me | Theorems.hex_fc.hex_3c.Thm_Auto_aux_smoothing_Ico_convolution_sub_R
-- name    : Auto.aux_smoothing_Ico_convolution_sub_R
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:01:53.036836+00:00
-- url     : https://prove2.me/theorems/fc3c7419-0925-5b02-b4f2-d85fbb9b7f89
-- title:
--   Auto: aux smoothing Ico convolution sub R
-- statement:
--   The Auto construction uses the aux smoothing Ico convolution sub R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1455-L1470
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1455-L1470

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section

theorem Auto.aux_smoothing_Ico_convolution_sub_R
    (b : windowBasedBumpFunctions) (k l : ℤ) :
    aux_realConvolution (aux_indicator (Set.Ico 0 1))
      (fun x ↦ aux_smoothing_R b k x - aux_smoothing_R b l x) =
      fun x ↦ aux_realConvolution (aux_indicator (Set.Ico 0 1)) (aux_smoothing_R b k) x -
        aux_realConvolution (aux_indicator (Set.Ico 0 1)) (aux_smoothing_R b l) x := by sorry
