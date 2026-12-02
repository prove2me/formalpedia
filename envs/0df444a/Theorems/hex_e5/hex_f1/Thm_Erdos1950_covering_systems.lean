-- Prove2me | Theorems.hex_e5.hex_f1.Thm_Erdos1950_covering_systems
-- name    : Erdos1950.covering_systems
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T10:35:35.883983+00:00
-- url     : https://prove2.me/theorems/e5f1a076-ad6f-5241-8fb2-83e536e2d668
-- title:
--   Two covering systems from Erdős (1950)
-- statement:
--   1. Every integer $n$ satisfies at least one of
--   $$n\equiv 0\ (2),\quad n\equiv 0\ (3),\quad n\equiv 1\ (4),\quad n\equiv 5\ (6),\quad n\equiv 7\ (12).$$
--   2. Every integer $n$ satisfies at least one of the fourteen congruences
--   $$0\ (3),\ 0\ (4),\ 0\ (5),\ 1\ (6),\ 6\ (8),\ 3\ (10),\ 5\ (12),\ 11\ (15),\ 7\ (20),\ 10\ (24),\ 2\ (30),\ 34\ (40),\ 59\ (60),\ 98\ (120),$$
--   a covering system none of whose moduli is $2$.
--
--   Erdős presents both as examples of covering systems; the second shows that modulus $2$ can be avoided.
--
--   **Formalization Note** Congruences are written with Lean's non-negative integer remainder `%`.
-- source:
--   P. Erdos, On integers of the form 2^k + p and some related problems, Summa Brasil. Math. 2, Fasc. 8 (1950), 113-123, https://www.renyi.hu/~p_erdos/1950-07.pdf p. 120, the two systems of congruences discussed after the proof of Theorem 3.

import Definitions.hex_41.hex_b5.Def_Erdos1950_Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Divisors

open Erdos1950

namespace Erdos1950
theorem covering_systems :
    (∀ n : ℤ, n % 2 = 0 ∨ n % 3 = 0 ∨ n % 4 = 1 ∨ n % 6 = 5 ∨ n % 12 = 7) ∧
    (∀ n : ℤ, n % 3 = 0 ∨ n % 4 = 0 ∨ n % 5 = 0 ∨ n % 6 = 1 ∨ n % 8 = 6 ∨ n % 10 = 3 ∨
      n % 12 = 5 ∨ n % 15 = 11 ∨ n % 20 = 7 ∨ n % 24 = 10 ∨ n % 30 = 2 ∨ n % 40 = 34 ∨
      n % 60 = 59 ∨ n % 120 = 98) := by sorry
end Erdos1950
