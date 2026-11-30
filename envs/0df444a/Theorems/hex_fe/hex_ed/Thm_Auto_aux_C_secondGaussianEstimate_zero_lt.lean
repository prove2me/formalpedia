-- Prove2me | Theorems.hex_fe.hex_ed.Thm_Auto_aux_C_secondGaussianEstimate_zero_lt
-- name    : Auto.aux_C_secondGaussianEstimate_zero_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:10:25.65413+00:00
-- url     : https://prove2.me/theorems/feed4009-296f-59ab-8c2c-b103753f42f7
-- title:
--   Auto: aux C second Gaussian Estimate zero lt
-- statement:
--   The first two small-order second-Gaussian constant estimates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13899-L13913
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13899-L13913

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

theorem Auto.aux_C_secondGaussianEstimate_zero_lt :
    C_secondGaussianEstimate 0 < (2 : ℝ) ^ 16 := by sorry
