-- Prove2me | Theorems.hex_eb.hex_40.Thm_Auto_aux_smoothing_Ico_mul_R_integrable
-- name    : Auto.aux_smoothing_Ico_mul_R_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:02:00.792618+00:00
-- url     : https://prove2.me/theorems/eb401d4b-71d8-483f-8a96-5b4fb9306d01
-- title:
--   Auto: aux smoothing Ico mul R integrable
-- statement:
--   The Auto construction uses the aux smoothing Ico mul R integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1439-L1453
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1439-L1453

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

theorem Auto.aux_smoothing_Ico_mul_R_integrable
    (b : windowBasedBumpFunctions) (ell : ℤ) (x : ℝ) :
    Integrable (fun y : ℝ => aux_indicator (Set.Ico 0 1) y *
      aux_smoothing_R b ell (x - y)) := by sorry
