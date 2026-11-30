-- Prove2me | Theorems.hex_f2.hex_b7.Thm_Auto_aux_C_gaussianBumpDecay_one_three_le
-- name    : Auto.aux_C_gaussianBumpDecay_one_three_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:52:53.697779+00:00
-- url     : https://prove2.me/theorems/f2b7c4a1-73a1-447f-927c-0f5b4733f5c2
-- title:
--   Auto: aux C gaussian Bump Decay one three le
-- statement:
--   The Auto construction uses the aux C gaussian Bump Decay one three le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12102-L12116
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12102-L12116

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

theorem Auto.aux_C_gaussianBumpDecay_one_three_le : C_gaussianBumpDecay 1 3 ≤ 576 := by sorry
