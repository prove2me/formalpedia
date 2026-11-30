-- Prove2me | Theorems.hex_fc.hex_51.Thm_Auto_aux_C_gaussianBumpEstimate_one_lt_95
-- name    : Auto.aux_C_gaussianBumpEstimate_one_lt_95
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:51:46.190724+00:00
-- url     : https://prove2.me/theorems/fc51ce9b-bccd-4312-ad63-bd124fd718bf
-- title:
--   Auto: aux C gaussian Bump Estimate one lt 95
-- statement:
--   The Auto construction uses the aux C gaussian Bump Estimate one lt 95 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11136-L11147
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11136-L11147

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

theorem Auto.aux_C_gaussianBumpEstimate_one_lt_95 :
    C_gaussianBumpEstimate 1 < 95 := by sorry
