-- Prove2me | Theorems.hex_f1.hex_23.Thm_Auto_aux_constantDerivativeDiagonalSquareRoot_two_lt
-- name    : Auto.aux_constantDerivativeDiagonalSquareRoot_two_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:50:23.111563+00:00
-- url     : https://prove2.me/theorems/f1235855-42a9-4969-97e7-6578a280cd2a
-- title:
--   Auto: aux constant Derivative Diagonal Square Root two lt
-- statement:
--   For `constantDerivativeDiagonalSquareRoot`, this supplies the displayed small numerical
--   bound for the retained stronger Gaussian coefficient.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9963-L9969
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9963-L9969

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

theorem Auto.aux_constantDerivativeDiagonalSquareRoot_two_lt :
    C_derivativeDiagonalSquareRoot 2 < 2 ^ 16 := by sorry
