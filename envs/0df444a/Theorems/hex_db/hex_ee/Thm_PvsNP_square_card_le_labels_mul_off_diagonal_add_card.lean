-- Prove2me | Theorems.hex_db.hex_ee.Thm_PvsNP_square_card_le_labels_mul_off_diagonal_add_card
-- name    : PvsNP.square_card_le_labels_mul_off_diagonal_add_card
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T21:36:12.729968+00:00
-- url     : https://prove2.me/theorems/dbee6ff0-3b94-4be8-9c82-3a325a042290
-- title:
--   Labelled samples force distinct same-label pairs
-- statement:
--   For a finite sample labelled in a finite set, its squared cardinality is at most the number of labels times the sum of its size and the number of distinct ordered pairs with matching labels.
-- source:
--   Adaptive sparse rejection and iterated replay with bounded schedule variability.

import Mathlib

theorem PvsNP.square_card_le_labels_mul_off_diagonal_add_card {Item Label : Type*}
    [DecidableEq Item] [DecidableEq Label] [Fintype Label]
    (sample : Finset Item) (label : Item → Label) :
    sample.card ^ 2 ≤ Fintype.card Label *
      (sample.card + ((sample ×ˢ sample).filter
        (fun p => p.1 ≠ p.2 ∧ label p.1 = label p.2)).card) := by sorry
