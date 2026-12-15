-- Prove2me | Theorems.hex_dc.hex_41.Thm_WilsonFactorials_composite_double
-- name    : WilsonFactorials.composite_double
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:11:38.438111+00:00
-- url     : https://prove2.me/theorems/dc417dc2-6df2-5db1-a33e-6d0c7a67cab0
-- title:
--   Odd composites n > 9 divide (n-1)!!
-- statement:
--   Let $n > 9$ be an odd composite number. Then $n \mid (n-1)!!$, where $(n-1)!! = (n-1)(n-3)\cdots 2$.
--
--   _Role:_ Theorem 6 of Aebi–Cairns, the double-factorial analogue of the fact that a composite $n > 4$ divides $(n-1)!$. The bound is sharp: see `exception_nine`.
--
--   Source: C. Aebi and G. Cairns, *Generalizations of Wilson's theorem for double-, hyper-, sub- and superfactorials*, arXiv:1302.3676. Lean proof by Rasmus Østergaard, with assistance from ChatGPT.
-- source:
--   C. Aebi and G. Cairns, Generalizations of Wilson's theorem for double-, hyper-, sub- and superfactorials, https://arxiv.org/abs/1302.3676, Theorem 6

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Factorial.SuperFactorial
import Definitions.hex_fd.hex_26.Def_WilsonFactorials

open Nat Finset

theorem WilsonFactorials.composite_double (n : ℕ) (ho : Odd n) (hn : 9 < n) (hc : ¬ n.Prime) :
    n ∣ doubleFactorial (n - 1) := by sorry
