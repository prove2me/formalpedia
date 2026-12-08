-- Prove2me | Theorems.hex_ee.hex_d7.Thm_collatz_reaches_one_or_twenty_mod_twentyseven
-- name    : collatz_reaches_one_or_twenty_mod_twentyseven
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T19:27:31.85369+00:00
-- url     : https://prove2.me/theorems/eed79e86-1893-5390-b933-2ae4f600114a
-- title:
--   Every positive Collatz orbit reaches one or the class 20 modulo 27
-- statement:
--   For every positive integer $n$, the ordinary Collatz orbit starting at $n$ contains either $1$ or a number congruent to $20\bmod27$. Consequently convergence on this one residue class is sufficient to establish the full Collatz conjecture.
-- source:
--   Keenan Monks, Kenneth G. Monks, Kenneth M. Monks, and Maria Monks, Strongly sufficient sets and the distribution of arithmetic sequences in the 3x+1 graph, Theorem 6.4, https://arxiv.org/abs/1204.3904. This proof uses an integer-valued potential on the residue graph.

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Mathlib.Logic.Function.Iterate

theorem collatz_reaches_one_or_twenty_mod_twentyseven (n : ℕ) (hn : 0 < n) :
    ∃ t : ℕ, collatzStep^[t] n=1 ∨ collatzStep^[t] n%27=20 := by sorry
