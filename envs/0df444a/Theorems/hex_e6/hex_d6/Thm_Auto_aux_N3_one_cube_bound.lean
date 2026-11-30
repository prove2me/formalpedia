-- Prove2me | Theorems.hex_e6.hex_d6.Thm_Auto_aux_N3_one_cube_bound
-- name    : Auto.aux_N3_one_cube_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:53:46.991163+00:00
-- url     : https://prove2.me/theorems/e6d651f2-aeb3-4d1f-9a19-3a370869e47a
-- title:
--   Auto: aux N3 one cube bound
-- statement:
--   The Auto construction uses the aux N3 one cube bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12620-L12628
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12620-L12628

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

theorem Auto.aux_N3_one_cube_bound :
    C_gaussianBumpDecay 1 5 * C_gaussianBumpDecay 1 5 * C_gaussianBumpDecay 1 5 ≤
      25920 * 25920 * 25920 := by sorry
