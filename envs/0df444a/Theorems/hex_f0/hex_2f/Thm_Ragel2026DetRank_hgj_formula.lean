-- Prove2me | Theorems.hex_f0.hex_2f.Thm_Ragel2026DetRank_hgj_formula
-- name    : Ragel2026DetRank.hgj_formula
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:03:43.332048+00:00
-- url     : https://prove2.me/theorems/f02f89f3-638a-551e-8cf8-a6fe8d6bce95
-- title:
--   The Houston-Goucher-Johnston formula
-- statement:
--   In characteristic 2, det(X) is the sum over subsets S of [n] with |S| ≠ 1 of the product over r of (sum over c in S △ {r} of x_{r,c}).
-- source:
--   I. Ragel, The Tensor Rank of the n x n Determinant over F_2 is 2^n - n, arXiv:2612.14642 (2026), Section 1, formula displayed after Eq. (1), due to Houston, Goucher and Johnston (2024)

import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
import Mathlib

namespace Ragel2026DetRank

open Finset Module
open scoped TensorProduct

theorem hgj_formula {F : Type} [Field F] {n : ℕ} [CharP F 2] (X : Matrix (Fin n) (Fin n) F) :
    X.det = ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card ≠ 1),
      ∏ r, ∑ c ∈ symmDiff S {r}, X r c := by
  sorry

end Ragel2026DetRank
