-- Prove2me | Theorems.hex_e7.hex_36.Thm_MazurTransfer_order27_ttwo2_block_4_7
-- name    : MazurTransfer.order27_ttwo2_block_4_7
-- status  : Proved
-- author  : @Vas
-- created : 2026-10-06T16:36:09.653648+00:00
-- url     : https://prove2.me/theorems/e736bd92-4553-475a-8bc1-0d4e23526cfe
-- title:
--   Order-27 term 2: coefficients 4–7
-- statement:
--   For every rational parameter $f$, coefficients 4 through 7 of the two fixed univariate polynomials agree. The left polynomial is the indicated numerator-block sum times the denominator; the right is the remainder sum plus the quotient sum times the trisection polynomial. This is a universal identity in $f$, not sampling of finitely many parameter values. The coefficient blocks and degree bounds imply the complete polynomial equality.
-- source:
--   User MazurTheorem WIP at 54d43d8dda8a6fcf069cc02a815f850d762c5c0c. Original tlTTwo_s2 signature and rational function bodies selected using Lean AST byte ranges. Balanced exact integer coefficient models are checked against every original function by Lean. The downstream consumer is the complete original quotient identity; all parameters, the original trisection hypothesis, and the conclusion are preserved.

import Definitions.hex_f0.hex_b9.Def_MazurTransfer_Order27TTwo2PolynomialData
import Definitions.hex_55.hex_36.Def_MazurTransfer_Order27TTwo2CoefficientData
open Polynomial MazurTransfer.Order27TTwo2Polynomial

theorem MazurTransfer.order27_ttwo2_block_4_7 :
∀ (f : ℚ),
((leftSide f).coeff 4 = (rightSide f).coeff 4) ∧
((leftSide f).coeff 5 = (rightSide f).coeff 5) ∧
((leftSide f).coeff 6 = (rightSide f).coeff 6) ∧
((leftSide f).coeff 7 = (rightSide f).coeff 7) := by sorry
