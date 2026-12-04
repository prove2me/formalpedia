-- Prove2me | Theorems.hex_f6.hex_0c.Thm_LefebvreLemmas_comb_catalan_eq_choose_sub_choose
-- name    : LefebvreLemmas.comb_catalan_eq_choose_sub_choose
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:02.973476+00:00
-- url     : https://prove2.me/theorems/f60cf195-f677-53bf-92e6-31226252c145
-- title:
--   Catalan choose sub
-- statement:
--   For every $n \in \mathbb{N}$, the Catalan number satisfies $C_n = \binom{2n}{n} - \binom{2n}{n+1}$ (natural subtraction, exact here since $\binom{2n}{n+1}\le\binom{2n}{n}$).
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_catalan_eq_choose_sub_choose (n : ℕ) :
    catalan n = (2 * n).choose n - (2 * n).choose (n + 1) := by sorry
end LefebvreLemmas
