-- Prove2me | Theorems.hex_fc.hex_16.Thm_Auto_aux_phiThreeSmall_annulus_abs_lower
-- name    : Auto.aux_phiThreeSmall.annulus_abs_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:04:06.287374+00:00
-- url     : https://prove2.me/theorems/fc162829-c36f-5828-a727-b48a03648fc3
-- title:
--   aux phi Three Small: annulus abs lower
-- statement:
--   The aux phi Three Small construction uses the annulus abs lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2933-L2941
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2933-L2941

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

theorem Auto.aux_phiThreeSmall.annulus_abs_lower {x : ℝ} (hx : x ∈ aux_frequencyAnnulus) :
    1 / 4 ≤ |x| := by sorry
