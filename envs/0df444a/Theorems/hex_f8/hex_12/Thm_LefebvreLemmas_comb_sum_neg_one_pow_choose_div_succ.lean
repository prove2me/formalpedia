-- Prove2me | Theorems.hex_f8.hex_12.Thm_LefebvreLemmas_comb_sum_neg_one_pow_choose_div_succ
-- name    : LefebvreLemmas.comb_sum_neg_one_pow_choose_div_succ
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:02.936758+00:00
-- url     : https://prove2.me/theorems/f81265c2-9eda-5187-b915-1e2b0559726f
-- title:
--   Alt choose div succ sum
-- statement:
--   For every $n \in \mathbb{N}$, $\displaystyle \sum_{k=0}^{n}\frac{(-1)^k}{k+1}\binom{n}{k} = \frac{1}{n+1}$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_sum_neg_one_pow_choose_div_succ (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * n.choose k / (k + 1) = 1 / (n + 1) := by sorry
end LefebvreLemmas
