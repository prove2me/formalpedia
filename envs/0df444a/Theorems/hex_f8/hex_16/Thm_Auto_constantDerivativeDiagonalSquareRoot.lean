-- Prove2me | Theorems.hex_f8.hex_16.Thm_Auto_constantDerivativeDiagonalSquareRoot
-- name    : Auto.constantDerivativeDiagonalSquareRoot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:26:56.943807+00:00
-- url     : https://prove2.me/theorems/f8165f02-0a86-5421-b673-e8c4371fff96
-- title:
--   Auto: constant Derivative Diagonal Square Root
-- statement:
--   **Lemma (constant $C_{\text{derivative of diagonal square root},N}$).**
--
--   For every $N\ge1$,
--
--   $$
--   C_{\text{derivative of diagonal square root},N}
--   \le2^{1+\max((N+1)^2+4,15)}.
--   $$
--
--   Moreover,
--
--   $$
--   C_{\text{derivative of diagonal square root},2}=9\cdot2^{12}\sqrt2<2^{16}.
--   $$
--
--   See also `Auto.derivativeDiagonalSquareRoot_differentiable`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9989-L10024
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9989-L10024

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

theorem Auto.constantDerivativeDiagonalSquareRoot :
    (∀ N : ℕ, 1 ≤ N →
      C_derivativeDiagonalSquareRoot N ≤
        (2 : ℝ) ^ (1 + max ((N + 1) ^ 2 + 4) 15)) ∧
    C_derivativeDiagonalSquareRoot 2 = 9 * 2 ^ 10 * Real.sqrt 19 ∧
    C_derivativeDiagonalSquareRoot 2 < 2 ^ 16 := by sorry
