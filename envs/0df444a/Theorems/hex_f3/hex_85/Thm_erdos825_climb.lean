-- Prove2me | Theorems.hex_f3.hex_85.Thm_erdos825_climb
-- name    : erdos825_climb
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-19T03:32:02.715262+00:00
-- url     : https://prove2.me/theorems/f3856f67-1b33-524d-9a07-3ba328aa526d
-- title:
--   Subset-sum interval climbing lemma (Erdos 825 Theorem 23)
-- statement:
--   If the subset sums of a finite set D of natural numbers cover the entire integer interval [E, E + F], and t is a natural number not in D with t <= F + 1, then the subset sums of insert t D cover the extended interval [E, E + F + t].
-- source:
--   https://github.com/m66se/mathematical/issues/1805

import Mathlib

open Finset

theorem erdos825_climb (D : Finset ℕ) (E F t : ℕ)
    (h : ∀ k ≤ F, ∃ T ⊆ D, ∑ x ∈ T, x = E + k) (ht : t ∉ D) (htF : t ≤ F + 1) :
    ∀ k ≤ F + t, ∃ T ⊆ insert t D, ∑ x ∈ T, x = E + k := by sorry
