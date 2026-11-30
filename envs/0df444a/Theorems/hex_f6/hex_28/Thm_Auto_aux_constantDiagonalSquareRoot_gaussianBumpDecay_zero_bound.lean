-- Prove2me | Theorems.hex_f6.hex_28.Thm_Auto_aux_constantDiagonalSquareRoot_gaussianBumpDecay_zero_bound
-- name    : Auto.aux_constantDiagonalSquareRoot_gaussianBumpDecay_zero_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:17.290805+00:00
-- url     : https://prove2.me/theorems/f6280b3a-eb16-5bfa-92ce-46327c75b5b3
-- title:
--   Auto: aux constant Diagonal Square Root gaussian Bump Decay zero bound
-- statement:
--   For `constantDiagonalSquareRoot`, this is the required zero-order Gaussian
--   constant estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9817-L9833
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9817-L9833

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

theorem Auto.aux_constantDiagonalSquareRoot_gaussianBumpDecay_zero_bound (N : ℕ) :
    C_gaussianBumpDecay 0 N ≤ (2 : ℝ) ^ ((N + 1) ^ 2) := by sorry
