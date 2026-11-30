-- Prove2me | Theorems.hex_e8.hex_79.Thm_Auto_aux_phiThreeSmall_scaled_outside
-- name    : Auto.aux_phiThreeSmall.scaled_outside
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:04:20.477275+00:00
-- url     : https://prove2.me/theorems/e8790f47-473b-44ac-9dab-3d7ed9ba7d39
-- title:
--   aux phi Three Small: scaled outside
-- statement:
--   The aux phi Three Small construction uses the scaled outside property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2943-L2957
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2943-L2957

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
open Auto.aux_phiThreeSmall
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal

theorem Auto.aux_phiThreeSmall.scaled_outside (k : ℤ) (hk : k < -2) (x : ℝ)
    (hx : 1 / 4 ≤ |x|) :
    (2 : ℝ) ^ (-k) * x ∉ Set.Icc (-1 : ℝ) 1 := by sorry
