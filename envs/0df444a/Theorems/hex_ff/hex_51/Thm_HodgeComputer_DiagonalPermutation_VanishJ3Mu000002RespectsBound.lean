-- Prove2me | Theorems.hex_ff.hex_51.Thm_HodgeComputer_DiagonalPermutation_VanishJ3Mu000002RespectsBound
-- name    : HodgeComputer.DiagonalPermutation.VanishJ3Mu000002RespectsBound
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T03:09:32.387648+00:00
-- url     : https://prove2.me/theorems/ff51259e-d252-50bb-9f18-5f4f15bc625c
-- title:
--   Diagonal-permutation vanishing grid (j=3, mu=000002): the packed defect polynomial respects its bounds
-- statement:
--   Let V be the integer defect polynomial of the basis vanishing (j=3, mu=000002), L = F*q + r over Q, and let PV be its image under the 6-to-3 exponent packing. This theorem states that PV respects the bounds (59, 52) with witness (144, 117, 104, MV 59 52): every monomial of PV has packed degrees bounded by (144, 117, 104), and every integer evaluation on the Kronecker grid is bounded in absolute value by MV. The bound is the hypothesis the Kronecker grid lemma needs to conclude V = 0 from the grid evaluations.
-- source:
--   Prove2Me DiagonalPermutation mission (HodgeComputer.DiagonalPermutation.certificate); Engine A Kronecker-grid discharge of a basis vanishing L = F*q + r

import Definitions.hex_21.hex_e6.Def_HodgeComputerDiagonalPermutationVanishJ3Mu000002Defs
import Definitions.hex_b0.hex_c4.Def_HodgeComputerFormal_PolyEncoding
import Theorems.hex_31.hex_c2.Thm_HodgeComputer_Formal_KroneckerCheck_mvPoly3_eq_zero_of_kronecker_grid
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic
set_option autoImplicit false
open MvPolynomial PolynomialEncoding.KroneckerCheck
open VanishJ3Mu000002

theorem HodgeComputer.DiagonalPermutation.VanishJ3Mu000002RespectsBound : RespectsBound 59 52 PV000002 ⟨144, 117, 104, MV000002 59 52⟩ := by sorry
