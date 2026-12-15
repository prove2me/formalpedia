-- Prove2me | Theorems.hex_eb.hex_b5.Thm_BBMS2026_P_two_formula
-- name    : BBMS2026.P_two_formula
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T18:21:03.877903+00:00
-- url     : https://prove2.me/theorems/ebb5f791-a36a-5396-bbaa-a4b9206b8f7e
-- title:
--   Corollary 4 (BHMS24): P(n,2) = n!/2^floor(n/2)
-- statement:
--   P(n,2) = n! / 2^floor(n/2).
-- source:
--   J. Baker, S. Bereg, Z. Miller and I. H. Sudborough, On Formulas and Bounds for Chebyshev Permutation Arrays, arXiv:2612.20285 (2026), Corollary 4 (label Two, cited from BHMS24)

import Definitions.hex_40.hex_64.Def_BBMS2026_Defs
import Mathlib

namespace BBMS2026

open Finset

theorem P_two_formula (n : ℕ) : P n 2 = n.factorial / 2 ^ (n / 2) := by
  sorry

end BBMS2026
