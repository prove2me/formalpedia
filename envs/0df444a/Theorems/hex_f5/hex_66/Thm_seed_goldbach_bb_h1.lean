-- Prove2me | Theorems.hex_f5.hex_66.Thm_seed_goldbach_bb_h1
-- name    : seed_goldbach_bb_h1
-- status  : Open
-- author  : @Kdu0309
-- created : 2026-12-10T01:42:20.149102+00:00
-- url     : https://prove2.me/theorems/f56654bf-8593-5f17-828c-f4e7bf188a70
-- title:
--   Goldbach residue class 1
-- statement:
--   For every natural number k, the even integer 4k+4 is a sum of two primes. Equivalently the finite prime-pair existence test is true. This is the first open residue-class hypothesis in the Goldbach R5 reduction.
-- source:
--   https://github.com/lefttosolve2/open-math-agents/pull/238484

import Mathlib

theorem seed_goldbach_bb_h1 : ∀ k : Nat, (!decide (∃ p : Fin (4 * k + 5), ∃ q : Fin (4 * k + 5),
    Nat.Prime p.val ∧ Nat.Prime q.val ∧ 4 * k + 4 = p.val + q.val)) = false := by sorry
