-- Prove2me | Theorems.hex_e7.hex_5c.Thm_Auto_aux_N3_two_one_bound
-- name    : Auto.aux_N3_two_one_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:53:49.393585+00:00
-- url     : https://prove2.me/theorems/e75c3a51-5707-4e5d-a547-49ad000b51b8
-- title:
--   Auto: aux N3 two one bound
-- statement:
--   The Auto construction uses the aux N3 two one bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12630-L12634
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12630-L12634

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

theorem Auto.aux_N3_two_one_bound :
    C_gaussianBumpDecay 2 5 * C_gaussianBumpDecay 1 5 ≤ 328320 * 25920 := by sorry
