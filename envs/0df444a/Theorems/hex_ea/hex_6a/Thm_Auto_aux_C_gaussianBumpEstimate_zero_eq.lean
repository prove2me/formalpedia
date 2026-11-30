-- Prove2me | Theorems.hex_ea.hex_6a.Thm_Auto_aux_C_gaussianBumpEstimate_zero_eq
-- name    : Auto.aux_C_gaussianBumpEstimate_zero_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:51:20.259249+00:00
-- url     : https://prove2.me/theorems/ea6a050a-b1d1-547c-8f93-5d0c30542439
-- title:
--   Auto: aux C gaussian Bump Estimate zero eq
-- statement:
--   The Auto construction uses the aux C gaussian Bump Estimate zero eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11101-L11103
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11101-L11103

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_C_gaussianBumpEstimate_zero_eq :
    C_gaussianBumpEstimate 0 = Real.exp Real.pi := by sorry
