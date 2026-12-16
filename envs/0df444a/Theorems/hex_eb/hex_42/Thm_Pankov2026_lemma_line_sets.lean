-- Prove2me | Theorems.hex_eb.hex_42.Thm_Pankov2026_lemma_line_sets
-- name    : Pankov2026.lemma_line_sets
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T22:29:28.435378+00:00
-- url     : https://prove2.me/theorems/eb426522-6aac-55bd-9b5a-c59ee4f8307c
-- title:
--   Set identity behind Lemma 2
-- statement:
--   If A, B, C have 2m elements and pairwise intersections of m elements, then C = A symmetric difference B iff A, B, C have no common element.
-- source:
--   M. Pankov, Hadamard designs obtained from binary simplex codes by hyperplane replacement, arXiv:2612.19707 (2026), Proof of Lemma 2

import Definitions.hex_52.hex_49.Def_Pankov2026_Defs
import Mathlib

namespace Pankov2026


theorem lemma_line_sets {α : Type*} [DecidableEq α] (m : ℕ) (A B C : Finset α)
    (hA : A.card = 2 * m) (hB : B.card = 2 * m) (hC : C.card = 2 * m)
    (hAB : (A ∩ B).card = m) (hAC : (A ∩ C).card = m) (hBC : (B ∩ C).card = m) :
    C = symmDiff A B ↔ A ∩ B ∩ C = ∅ := by
  sorry

end Pankov2026
