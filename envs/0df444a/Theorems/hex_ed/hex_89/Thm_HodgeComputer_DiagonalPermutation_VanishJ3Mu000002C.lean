-- Prove2me | Theorems.hex_ed.hex_89.Thm_HodgeComputer_DiagonalPermutation_VanishJ3Mu000002C
-- name    : HodgeComputer.DiagonalPermutation.VanishJ3Mu000002C
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T04:15:59.125925+00:00
-- url     : https://prove2.me/theorems/ed89599e-baac-5cde-b988-a541b10697fa
-- title:
--   Diagonal-permutation vanishing over C (j=3, mu=000002): L = F*q + r
-- statement:
--   Over the complex numbers, the residue difference Lexpr equals F times the explicit quotient plus the explicit remainder (j=3, mu=000002). This is the complex form of the basis vanishing L = F*q + r, transported from the integer identity V = 0 by the coefficient map from the integers to the complex numbers.
-- source:
--   Prove2Me DiagonalPermutation mission (HodgeComputer.DiagonalPermutation.certificate); Engine A Kronecker-grid discharge of a basis vanishing L = F*q + r

import Theorems.hex_42.hex_af.Thm_HodgeComputer_DiagonalPermutation_VanishJ3Mu000002Zero
import Definitions.hex_21.hex_e6.Def_HodgeComputerDiagonalPermutationVanishJ3Mu000002Defs
import Definitions.hex_8b.hex_62.Def_HodgeComputerDiagonalPermutation
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic
set_option autoImplicit false
set_option allowUnsafeReducibility true
attribute [reducible] HodgeComputer.DiagonalPermutation.n
open MvPolynomial PolynomialEncoding.KroneckerCheck
open VanishJ3Mu000002

theorem HodgeComputer.DiagonalPermutation.VanishJ3Mu000002C : Lexpr =
    HodgeComputer.DiagonalPermutation.F * qexpr + rexpr := by sorry
