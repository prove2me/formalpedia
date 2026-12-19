-- Prove2me | Theorems.hex_f7.hex_44.Thm_Gabric2026_lem_child_periods
-- name    : Gabric2026.lem_child_periods
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T21:03:19.572479+00:00
-- url     : https://prove2.me/theorems/f744e900-2810-5878-bddf-8b69373a124c
-- title:
--   Lemma 8: periods of children in the palindrome tree
-- statement:
--   For a nonempty vertex r of the palindrome tree of any word, each child u has per(u) = |u| - |r| >= per(r), and at most one child has per(u) < max(per(r), |r| + 1 - per(r)).
-- source:
--   D. Gabric, Enumeration of rich words, arXiv:2612.24754 (2026), Lemma 8

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

namespace Gabric2026


theorem lem_child_periods {α : Type*} [DecidableEq α] (w r : List α) (hr : r ∈ palFactors w) :
    (∀ u ∈ palFactors w, lpps u = r → per u = u.length - r.length ∧ per r ≤ per u) ∧
    ((palFactors w).filter (fun u => lpps u = r ∧
        per u < max (per r) (r.length + 1 - per r))).card ≤ 1 := by
  sorry

end Gabric2026
