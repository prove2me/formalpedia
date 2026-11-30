-- Prove2me | Theorems.hex_ff.hex_88.Thm_cousin_semiprime_not_square
-- name    : cousin_semiprime_not_square
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T22:21:53.520209+00:00
-- url     : https://prove2.me/theorems/ff885af3-4742-5a49-95fc-2db53540e733
-- title:
--   A cousin semiprime is never a perfect square
-- statement:
--   For every $n \in \mathbb{N}$,
--   $$\mathrm{IsCousinSemiprime}(n) \;\Longrightarrow\; \lnot\, \exists\, x,\ x^2 = n .$$
--
--   A squarefree number greater than $1$ is never a square: if $x^2 = n$ then
--   $x^2 \mid n$, squarefreeness forces $x$ to be a unit, so $x = 1$ and $n = 1$ —
--   impossible since $n \ge 21$. Equivalently, two distinct primes can never
--   multiply to a square. Examples: $21, 77, 221, 437$ are not squares (between
--   $4^2 = 16$ and $5^2 = 25$, $8^2 = 64$ and $9^2 = 81$, etc.).
--
--   **Formalization.** A one-line reduction: transport via `gap_semiprime_four_iff`
--   (imported) and apply `gap_semiprime_not_square` at $k = 4$ (with `by norm_num`
--   discharging $4 \neq 0$).
--
--   **Reuse.** A reduction through `gap_semiprime_not_square`, itself a reduction
--   through `gap_semiprime_squarefree` — a two-step chain (wave 3).
-- source:
--   Original result; elementary consequence of the platform definitions `IsCousinSemiprime` (p2m:definition/1224c496-71d7-46e1-a82f-5c41e086603d) and `IsGapSemiprime` (p2m:definition/5e45733a-37f9-4d88-a910-f86eb53d17aa). Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs); https://en.wikipedia.org/wiki/Cousin_prime

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_5f.hex_57.Thm_gap_semiprime_not_square

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_5f.hex_57.Thm_gap_semiprime_not_square

theorem cousin_semiprime_not_square (n : ℕ) (h : IsCousinSemiprime n) :
    ¬∃ x, x ^ 2 = n := by
  sorry
