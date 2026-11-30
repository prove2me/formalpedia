-- Prove2me | Theorems.hex_f7.hex_cb.Thm_Auto_aux_C_secondGaussianEstimate_three_lt
-- name    : Auto.aux_C_secondGaussianEstimate_three_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:55:06.123008+00:00
-- url     : https://prove2.me/theorems/f7cbb5a6-c687-467c-b518-85e30446518f
-- title:
--   Auto: aux C second Gaussian Estimate three lt
-- statement:
--   The Auto construction uses the aux C second Gaussian Estimate three lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14112-L14116
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14112-L14116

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

theorem Auto.aux_C_secondGaussianEstimate_three_lt :
    C_secondGaussianEstimate 3 < (2 : ℝ) ^ 60 := by sorry
