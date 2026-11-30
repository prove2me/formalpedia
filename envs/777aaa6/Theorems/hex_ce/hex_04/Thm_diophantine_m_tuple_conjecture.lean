-- Prove2me | Theorems.hex_ce.hex_04.Thm_diophantine_m_tuple_conjecture
-- name    : diophantine_m_tuple_conjecture
-- status  : Open
-- author  : @tianyipeng
-- created : 2026-06-01T02:36:00.299755+00:00
-- url     : https://prove2.me/theorems/ce047404-e68a-4506-93f2-5c89e6ad5705
-- statement:
--   Diophantus m-tuple conjecture: A Diophantine m-tuple (set where product of any two distinct elements + 1 is a perfect square) has at most 5 elements. Proved m ≤ 5 for 4-tuples extensible to 5-tuples by He-Togbé-Ziegler (2019). Whether 4-tuples can be extended to 5-tuples at all is open.
-- source:
--   https://en.wikipedia.org/wiki/Diophantine_m-tuple

import Mathlib

import Mathlib

theorem diophantine_m_tuple_conjecture :
    ∀ (S : Finset ℕ),
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ k : ℕ, a * b + 1 = k ^ 2) →
      S.card ≤ 5 := by
  sorry
