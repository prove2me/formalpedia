-- Prove2me | Theorems.hex_dd.hex_de.Thm_HodgeComputer_DiagonalPermutation_HexD6HevSliceD3b
-- name    : HodgeComputer.DiagonalPermutation.HexD6HevSliceD3b
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T11:02:39.17332+00:00
-- url     : https://prove2.me/theorems/ddde53e3-dc11-5425-9eac-2f51c973270f
-- title:
--   Diagonal-permutation hex grid: Kronecker evaluations vanish on slice D3b (q in {-39, 39})
-- statement:
--   For the packed defect polynomial PD6 of the DiagonalPermutation hex identity, with base D6B, the integer evaluation at (D6B, q, t) vanishes for every t in [-59, 59] and every q in {-39, 39}. These are the Kronecker-grid evaluations: together with the RespectsBound hypothesis they feed the platform Kronecker grid lemma to prove D6 = 0. This node covers one slice of the 93 grid points.
-- source:
--   Prove2Me DiagonalPermutation mission (HodgeComputer.DiagonalPermutation.certificate); Engine A Kronecker-grid discharge of the hex identity R = F * q + r

import Definitions.hex_e2.hex_a4.Def_HodgeComputerDiagonalPermutationHexGridDefs
import Definitions.hex_b0.hex_c4.Def_HodgeComputerFormal_PolyEncoding
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic
set_option autoImplicit false
open MvPolynomial PolynomialEncoding.KroneckerCheck

theorem HodgeComputer.DiagonalPermutation.HexD6HevSliceD3b : (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) (-39) t) PD6 = 0) ∧
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) 39 t) PD6 = 0) := by sorry
