-- Prove2me | Theorems.hex_de.hex_47.Thm_Auto_aux_N2_left_term_le
-- name    : Auto.aux_N2_left_term_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:53:09.542698+00:00
-- url     : https://prove2.me/theorems/de47dde8-053d-4fc4-ab53-5cdd68c071cd
-- title:
--   Auto: aux N2 left term le
-- statement:
--   The Auto construction uses the aux N2 left term le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12192-L12223
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12192-L12223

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

theorem Auto.aux_N2_left_term_le :
    C_derivativeEstimateForG ((OrderedFinpartition.atomic 1).extendLeft).length *
        ∏ j, C_gaussianBumpDecay
          ((OrderedFinpartition.atomic 1).extendLeft.partSize j) 4 ≤
      54 * 3600 * 3600 := by sorry
