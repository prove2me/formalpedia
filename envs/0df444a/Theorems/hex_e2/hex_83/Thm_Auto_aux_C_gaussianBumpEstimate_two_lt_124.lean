-- Prove2me | Theorems.hex_e2.hex_83.Thm_Auto_aux_C_gaussianBumpEstimate_two_lt_124
-- name    : Auto.aux_C_gaussianBumpEstimate_two_lt_124
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:57:16.16719+00:00
-- url     : https://prove2.me/theorems/e28358b0-53b1-5405-af05-6a117f07fe53
-- title:
--   Auto: aux C gaussian Bump Estimate two lt 124
-- statement:
--   The Auto construction uses the aux C gaussian Bump Estimate two lt 124 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11149-L11161
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11149-L11161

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

theorem Auto.aux_C_gaussianBumpEstimate_two_lt_124 :
    C_gaussianBumpEstimate 2 < 124 := by sorry
