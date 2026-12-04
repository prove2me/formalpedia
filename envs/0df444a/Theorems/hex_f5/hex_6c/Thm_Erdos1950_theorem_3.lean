-- Prove2me | Theorems.hex_f5.hex_6c.Thm_Erdos1950_theorem_3
-- name    : Erdos1950.theorem_3
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T10:35:42.226586+00:00
-- url     : https://prove2.me/theorems/f56cdf37-1569-53d4-8ef8-d3370c494ea2
-- title:
--   Erdős: an arithmetic progression of odd numbers avoiding 2^k + p
-- statement:
--   There are natural numbers $a$ and $d$ with $d>0$ such that
--
--   1. every term $a+dm$ ($m=0,1,2,\dots$) is odd, and
--   2. no term is of the form $2^k+p$: for all $m,k\ge 0$ and every prime $p$,
--   $$a+dm \ne 2^k+p .$$
--
--   This is Theorem 3 of Erdős (1950), answering a question of Romanoff. It exhibits a whole arithmetic progression of odd numbers lies outside the set of sums of a power of two and a prime.
--
--   **Formalization Note** Exponents $k=0$ are included, which only strengthens the statement.
-- source:
--   P. Erdos, On integers of the form 2^k + p and some related problems, Summa Brasil. Math. 2, Fasc. 8 (1950), 113-123, https://www.renyi.hu/~p_erdos/1950-07.pdf p. 113, Theorem 3; proof p. 119.

import Definitions.hex_41.hex_b5.Def_Erdos1950_Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Divisors

open Erdos1950

namespace Erdos1950
theorem theorem_3 :
    ∃ a d : ℕ, 0 < d ∧ (∀ m : ℕ, Odd (a + d * m)) ∧
      ∀ m k p : ℕ, p.Prime → a + d * m ≠ 2 ^ k + p := by sorry
end Erdos1950
