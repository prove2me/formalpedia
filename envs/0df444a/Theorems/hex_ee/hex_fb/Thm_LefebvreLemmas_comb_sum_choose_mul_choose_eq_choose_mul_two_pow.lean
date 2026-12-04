-- Prove2me | Theorems.hex_ee.hex_fb.Thm_LefebvreLemmas_comb_sum_choose_mul_choose_eq_choose_mul_two_pow
-- name    : LefebvreLemmas.comb_sum_choose_mul_choose_eq_choose_mul_two_pow
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:04.508246+00:00
-- url     : https://prove2.me/theorems/eefbe379-1da0-5e22-a0dc-497a976f50ba
-- title:
--   Choose mul choose sum
-- statement:
--   For all $n,m \in \mathbb{N}$, $\displaystyle \sum_{k=0}^{n}\binom{n}{k}\binom{k}{m} = \binom{n}{m}\,2^{\,n-m}$ (natural subtraction in the exponent; both sides vanish when $m>n$).
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_sum_choose_mul_choose_eq_choose_mul_two_pow (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1), n.choose k * k.choose m = n.choose m * 2 ^ (n - m) := by sorry
end LefebvreLemmas
