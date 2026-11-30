-- Prove2me | Theorems.hex_ed.hex_7d.Thm_cousin_semiprime_succ_is_square
-- name    : cousin_semiprime_succ_is_square
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T16:13:11.080736+00:00
-- url     : https://prove2.me/theorems/ed7da193-f578-515f-8cb0-96aba747426a
-- title:
--   Four more than a cousin semiprime is a perfect square
-- statement:
--   For every $n \in \mathbb{N}$,
--   $$\mathrm{IsCousinSemiprime}(n) \;\Longrightarrow\; \exists\, k,\ \ n + 4 = k^2 .$$
--
--   If $n = p(p+4)$ then completing the square gives
--   $$n + 4 = p^2 + 4p + 4 = (p+2)^2 .$$
--   So four more than a cousin semiprime is always a perfect square, with root the
--   hinge prime $p + 2$ — the midpoint of the cousin pair. Examples: $21 + 4 = 25
--   = 5^2$, $77 + 4 = 81 = 9^2$, $221 + 4 = 225 = 15^2$, $437 + 4 = 441 = 21^2$.
--   Equivalently, every cousin semiprime is $4$ less than a square; this is the
--   gap-$4$ analogue of the twin identity $n + 1 = (p+1)^2$ for Edenic
--   semiprimes.
--
--   **Formalization.** Unpack the existential to $n = p(p+4)$ and return the
--   witness $p + 2$ with `exact ⟨p + 2, by ring⟩`.
--
--   **Reuse.** Direct — no imports beyond the definitions. Sibling of
--   `cousin_semiprime_sigma_four` and `cousin_semiprime_sum_two_squares`; the same
--   completing-the-square move appears in `gap_semiprime_ge`.
-- source:
--   Original result; elementary consequence of the platform definitions `IsCousinSemiprime` (p2m:definition/1224c496-71d7-46e1-a82f-5c41e086603d) and `IsGapSemiprime` (p2m:definition/5e45733a-37f9-4d88-a910-f86eb53d17aa). Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs); https://en.wikipedia.org/wiki/Cousin_prime

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

theorem cousin_semiprime_succ_is_square (n : ℕ) (h : IsCousinSemiprime n) :
    ∃ k, n + 4 = k ^ 2 := by
  sorry
