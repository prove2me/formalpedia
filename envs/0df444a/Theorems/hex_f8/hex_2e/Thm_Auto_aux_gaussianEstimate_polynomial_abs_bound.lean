-- Prove2me | Theorems.hex_f8.hex_2e.Thm_Auto_aux_gaussianEstimate_polynomial_abs_bound
-- name    : Auto.aux_gaussianEstimate_polynomial_abs_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:50:58.501352+00:00
-- url     : https://prove2.me/theorems/f82efbf7-5236-4025-a8dc-cda5859e1b48
-- title:
--   Auto: aux gaussian Estimate polynomial abs bound
-- statement:
--   For `Auto.gaussianEstimate`, the auxiliary polynomial is
--    bounded on the unit
--   interval by the sum of its coefficients.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10511-L10531
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10511-L10531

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

theorem Auto.aux_gaussianEstimate_polynomial_abs_bound (n : ℕ) (x : ℝ) (hx : |x| ≤ 1) :
    |aux_gaussianEstimate_polynomial n x| ≤
      ∑ l ∈ Finset.range (n / 2 + 1), aux_gaussianEstimate_coeff n l := by sorry
