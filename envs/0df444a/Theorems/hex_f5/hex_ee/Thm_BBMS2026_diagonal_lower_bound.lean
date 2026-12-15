-- Prove2me | Theorems.hex_f5.hex_ee.Thm_BBMS2026_diagonal_lower_bound
-- name    : BBMS2026.diagonal_lower_bound
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T18:22:35.836366+00:00
-- url     : https://prove2.me/theorems/f5ee41ac-47ab-50de-be9a-2cb66728f76e
-- title:
--   C(2d,d) <= P(2d,d)
-- statement:
--   For d >= 1 the permutations sigma_S (shifted to values 0..2d-1) form an array of C(2d,d) rows with pairwise Chebyshev distance at least d.
-- source:
--   J. Baker, S. Bereg, Z. Miller and I. H. Sudborough, On Formulas and Bounds for Chebyshev Permutation Arrays, arXiv:2612.20285 (2026), Proof of Theorem 5

import Definitions.hex_40.hex_64.Def_BBMS2026_Defs
import Mathlib

namespace BBMS2026

open Finset

theorem diagonal_lower_bound (d : ℕ) (hd : 1 ≤ d) : (2 * d).choose d ≤ P (2 * d) d := by
  sorry

end BBMS2026
