-- Prove2me | Theorems.hex_e7.hex_fe.Thm_Auto_aux_derivativeDiagonalSquareRoot_sqrt_succ_one_le
-- name    : Auto.aux_derivativeDiagonalSquareRoot_sqrt_succ_one_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:02:33.159438+00:00
-- url     : https://prove2.me/theorems/e7fe9b40-cc80-573f-8e81-89b71866c0db
-- title:
--   Auto: aux derivative Diagonal Square Root sqrt succ one le
-- statement:
--   For source label
--    `Auto.derivativeDiagonalSquareRoot_differentiable` and
--    public theorem
--   `derivativeDiagonalSquareRoot_bound`, this records that every Gaussian scale in the positive
--   mixture is at least one.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9050-L9053
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9050-L9053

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

theorem Auto.aux_derivativeDiagonalSquareRoot_sqrt_succ_one_le (n : ℕ) :
    1 ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by sorry
