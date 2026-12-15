-- Prove2me | Theorems.hex_e2.hex_50.Thm_Prove2MePlambeckSiegel03312_infinite_quotient
-- name    : Prove2MePlambeckSiegel03312.infinite_quotient
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T07:52:18.104689+00:00
-- url     : https://prove2.me/theorems/e250e8f9-5581-5925-83a0-0cd2288c0376
-- title:
--   Infinitely many inequivalent singletons with concrete contexts
-- statement:
--   For i<j and h_i=21+6i, the context (h_i,h_i) makes singleton h_i+1 winning and singleton h_j+1 losing, so these singletons are pairwise inequivalent under all-context equivalence. [Original source](https://arxiv.org/abs/math/0609825) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/plambeck-siegel-03312/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/plambeck-siegel-03312/AUDIT.md)
-- source:
--   Plambeck–Siegel, Appendix A.4 and Figure 7; restated as Liang Open Problem 6.1 (https://arxiv.org/abs/2611.29198v1), https://arxiv.org/abs/math/0609825

import Definitions.hex_c1.hex_e9.Def_Prove2MePlambeckSiegel03312

open Prove2MePlambeckSiegel03312

open scoped BigOperators

theorem Prove2MePlambeckSiegel03312.infinite_quotient (i j : ℕ) (hij : i < j) :
    winning [heap i,heap i,heap i+1] ∧ ¬ winning [heap i,heap i,heap j+1] ∧
    ¬ equivalent [heap i+1] [heap j+1] := by sorry
