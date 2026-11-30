-- Prove2me | Theorems.hex_e7.hex_31.Thm_Auto_aux_thetaPrimitive_tilde_complex_deriv
-- name    : Auto.aux_thetaPrimitive_tilde_complex_deriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:04:23.072661+00:00
-- url     : https://prove2.me/theorems/e731bdd8-1bce-5c0c-a43d-57a7ae79f9b1
-- title:
--   Auto: aux theta Primitive tilde complex deriv
-- statement:
--   The Auto construction uses the aux theta Primitive tilde complex deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3952-L3956
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3952-L3956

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

theorem Auto.aux_thetaPrimitive_tilde_complex_deriv
    (b : windowBasedBumpFunctions) (x : ℝ) :
    deriv (fun y : ℝ => (windowBasedBumpFunctions.thetaTilde b y : ℂ)) x =
      (windowBasedBumpFunctions.theta b x : ℂ) := by sorry
