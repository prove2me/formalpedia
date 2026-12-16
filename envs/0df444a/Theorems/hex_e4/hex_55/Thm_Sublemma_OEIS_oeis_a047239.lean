-- Prove2me | Theorems.hex_e4.hex_55.Thm_Sublemma_OEIS_oeis_a047239
-- name    : Sublemma.OEIS.oeis_a047239
-- status  : Open
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:17.250585+00:00
-- url     : https://prove2.me/theorems/e455e352-bb67-5f90-b005-eb0c8c8edc7d
-- title:
--   A greedy sequence avoiding sums of three terms
-- statement:
--   For positive $n$ set $a_n=3n-2$ for odd $n$ and $a_n=3n-4$ for even $n$. For $n\ge2$, show that $a_n$ is the least positive integer above $a_{n-1}$ unequal to every $a_i+a_j+a_k$ with $1\le i\le j\le k\le n$.
-- source:
--   https://oeis.org/A047239

import Mathlib.Algebra.Ring.Parity
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false

def a (n : ℕ) : ℕ := if n % 2 = 1 then 3 * n - 2 else 3 * n - 4

def Cand (n m : ℕ) : Prop :=
  0 < m ∧ a (n - 1) < m ∧ ∀ i j k, 1 ≤ i → i ≤ j → j ≤ k → k ≤ n → m ≠ a i + a j + a k

namespace Sublemma.OEIS
theorem oeis_a047239 : ∀ n : ℕ, 2 ≤ n → IsLeast {m | Cand n m} (a n) := by sorry
end Sublemma.OEIS
