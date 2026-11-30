-- Prove2me | Theorems.hex_e4.hex_14.Thm_Auto_aux_phiThree_factorA_scale_three_le
-- name    : Auto.aux_phiThree.factorA_scale_three_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:03:25.75213+00:00
-- url     : https://prove2.me/theorems/e414bd7c-fd0a-44cb-b300-75cb9ffae8ed
-- title:
--   aux phi Three: factor A scale three le
-- statement:
--   The aux phi Three construction uses the factor A scale three le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2282-L2289
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2282-L2289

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
open Auto.aux_phiThree

theorem Auto.aux_phiThree.factorA_scale_three_le (k : ℤ) (hk : (-2 : ℤ) ≤ k) :
    (2 : ℝ) ^ k * ((2 : ℝ) ^ (-k)) ^ (3 : ℕ) ≤ 16 := by sorry
