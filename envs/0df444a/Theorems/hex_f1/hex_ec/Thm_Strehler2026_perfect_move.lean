-- Prove2me | Theorems.hex_f1.hex_ec.Thm_Strehler2026_perfect_move
-- name    : Strehler2026.perfect_move
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:40:42.999753+00:00
-- url     : https://prove2.me/theorems/f1ece757-6531-57fb-b25c-e1416779e656
-- title:
--   Lemma 6: perfect moves
-- statement:
--   A move has Delta Psi = -3 exactly when y < z < x and y < w < x, i.e. it swaps the high card of pile i with the low card of pile i+1 with all inequalities strict.
-- source:
--   M. Strehler, Reversing piles of two cards by adjacent transpositions: values of OEIS A013927 up to n = 27, arXiv:2612.11309v1 (2026), Lemma 6

import Definitions.hex_cc.hex_09.Def_Strehler2026_Defs
import Mathlib

namespace Strehler2026

theorem perfect_move (pre post : Position) (x y z w : ℕ) (hxy : x ≠ y) :
    Psi (pre ++ ({y, z} : Multiset ℕ) :: ({x, w} : Multiset ℕ) :: post) - Psi (pre ++ ({x, z} : Multiset ℕ) :: ({y, w} : Multiset ℕ) :: post) = -3 ↔ y < z ∧ z < x ∧ y < w ∧ w < x := by sorry

end Strehler2026
