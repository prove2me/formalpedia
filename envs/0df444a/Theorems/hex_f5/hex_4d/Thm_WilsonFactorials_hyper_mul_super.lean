-- Prove2me | Theorems.hex_f5.hex_4d.Thm_WilsonFactorials_hyper_mul_super
-- name    : WilsonFactorials.hyper_mul_super
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:11:38.389744+00:00
-- url     : https://prove2.me/theorems/f54d084f-3260-548e-9c56-0461aefb4399
-- title:
--   Hyperfactorial times superfactorial
-- statement:
--   For all $n$, $H(n)\, \mathrm{sf}(n) = (n!)^{n+1}$, where $H(n) = \prod_{k=1}^{n} k^k$ is the hyperfactorial and $\mathrm{sf}(n) = \prod_{k=1}^{n} k!$.
--
--   _Role:_ identity used to deduce `hyper_wilson` from `super_wilson`.
--
--   Source: C. Aebi and G. Cairns, *Generalizations of Wilson's theorem for double-, hyper-, sub- and superfactorials*, arXiv:1302.3676. Lean proof by Rasmus Østergaard, with assistance from ChatGPT.
-- source:
--   C. Aebi and G. Cairns, Generalizations of Wilson's theorem for double-, hyper-, sub- and superfactorials, https://arxiv.org/abs/1302.3676, auxiliary identity for Theorem 5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Factorial.SuperFactorial
import Definitions.hex_fd.hex_26.Def_WilsonFactorials

open Nat Finset

theorem WilsonFactorials.hyper_mul_super (n : ℕ) :
    WilsonFactorials.hyperFactorial n * superFactorial n = (n !) ^ (n + 1) := by sorry
