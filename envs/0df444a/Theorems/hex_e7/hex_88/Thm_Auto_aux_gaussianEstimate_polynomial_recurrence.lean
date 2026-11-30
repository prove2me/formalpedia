-- Prove2me | Theorems.hex_e7.hex_88.Thm_Auto_aux_gaussianEstimate_polynomial_recurrence
-- name    : Auto.aux_gaussianEstimate_polynomial_recurrence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:50:57.095463+00:00
-- url     : https://prove2.me/theorems/e788abbe-6af4-4bd3-8866-78e395ea33b3
-- title:
--   Auto: aux gaussian Estimate polynomial recurrence
-- statement:
--   For `Auto.gaussianEstimate`, this gives the recurrence
--    satisfied by all of the
--   auxiliary polynomials.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10422-L10432
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10422-L10432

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

theorem Auto.aux_gaussianEstimate_polynomial_recurrence (n : ℕ) (x : ℝ) :
    aux_gaussianEstimate_polynomial (n + 1) x =
      deriv (aux_gaussianEstimate_polynomial n) x +
        2 * Real.pi * x * aux_gaussianEstimate_polynomial n x := by sorry
