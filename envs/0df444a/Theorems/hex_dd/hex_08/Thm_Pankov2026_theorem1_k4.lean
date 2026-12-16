-- Prove2me | Theorems.hex_dd.hex_08.Thm_Pankov2026_theorem1_k4
-- name    : Pankov2026.theorem1_k4
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T22:40:20.730041+00:00
-- url     : https://prove2.me/theorems/dd08f719-2018-5fd7-ab07-322a61f5bf73
-- title:
--   Theorem 1 for k = 4 from Example 9
-- statement:
--   With X = bar S_3, Y = bar S_3' and S = <Y, s_0>: S and S_4 are distinct 4-dimensional simplex codes, Y is a hyperplane of S, X a hyperplane of S_4, S intersect X = 0, (S \ Y) and (X \ {0}) are disjoint, and the supports of (S \ Y) union (X \ {0}) form a symmetric (15, 8, 4) design whose block vectors are exactly that set.
-- source:
--   M. Pankov, Hadamard designs obtained from binary simplex codes by hyperplane replacement, arXiv:2612.19707 (2026), Proof of Theorem 1, k = 4

import Definitions.hex_52.hex_49.Def_Pankov2026_Defs
import Mathlib

namespace Pankov2026


theorem theorem1_k4 :
    IsSimplexCode 4 (rowSpan rowsS) ∧ IsSimplexCode 4 (rowSpan rowsS4) ∧
    rowSpan rowsS ≠ rowSpan rowsS4 ∧
    IsHyperplaneOf (rowSpan rowsY4) (rowSpan rowsS) ∧
    IsHyperplaneOf (rowSpan rowsX4) (rowSpan rowsS4) ∧
    rowSpan rowsS ⊓ rowSpan rowsX4 = ⊥ ∧
    Disjoint ((rowSpan rowsS : Set (Fin 15 → ZMod 2)) \ rowSpan rowsY4)
      ((rowSpan rowsX4 : Set (Fin 15 → ZMod 2)) \ {0}) ∧
    ∃ B : Finset (Finset (Fin 15)), IsPaperDesignK4 B ∧
      IsSymmetricDesign Finset.univ B 15 8 4 ∧
      ∀ x, x ∈ ((rowSpan rowsS : Set (Fin 15 → ZMod 2)) \ rowSpan rowsY4) ∪
          ((rowSpan rowsX4 : Set (Fin 15 → ZMod 2)) \ {0}) ↔ ∃ b ∈ B, indVec b = x := by
  sorry

end Pankov2026
