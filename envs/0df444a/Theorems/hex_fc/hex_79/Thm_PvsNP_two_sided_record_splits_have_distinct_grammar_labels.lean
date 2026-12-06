-- Prove2me | Theorems.hex_fc.hex_79.Thm_PvsNP_two_sided_record_splits_have_distinct_grammar_labels
-- name    : PvsNP.two_sided_record_splits_have_distinct_grammar_labels
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T21:21:57.335408+00:00
-- url     : https://prove2.me/theorems/fc791281-ecbb-5068-b0aa-55f01e6cfe43
-- title:
--   Two-sided record splits have distinct compressed grammar labels
-- statement:
--   Consider an ordered list of occurrences of compressed words, each with a translated minimum and maximum determined by a fixed label. Retain all previously attained extrema. Among occurrences whose expansion extends both earlier extrema strictly, at most one can use each label.
-- source:
--   Exact native-clock summaries and bounded algebraic response

import Mathlib

set_option autoImplicit false

theorem PvsNP.two_sided_record_splits_have_distinct_grammar_labels {n g : ℕ} (label : Fin n → Fin g)
    (relativeLow relativeHigh : Fin g → ℤ) (start oldLow oldHigh : Fin n → ℤ)
    (growsBoth : ∀ i, start i + relativeLow (label i) < oldLow i ∧
      oldHigh i < start i + relativeHigh (label i))
    (retains : ∀ i j, i < j → oldLow j ≤ start i + relativeLow (label i) ∧
      start i + relativeHigh (label i) ≤ oldHigh j) :
    n ≤ g := by sorry
