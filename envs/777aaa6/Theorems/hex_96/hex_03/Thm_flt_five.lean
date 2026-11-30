-- Prove2me | Theorems.hex_96.hex_03.Thm_flt_five
-- name    : flt_five
-- status  : Proved
-- author  : @tianyipeng
-- created : 2026-05-11T08:33:34.6407+00:00
-- url     : https://prove2.me/theorems/96034e60-19b9-411e-9579-f8f76c8d9f8e
-- statement:
--   **FLT for $n=5$.** No positive integers $a, b, c$ satisfy $a^5 + b^5 = c^5$. First proved by Dirichlet (1825) and Legendre (1830) independently, using descent in $\mathbb{Z}[\zeta_5]$ where $\zeta_5$ is a primitive 5th root of unity.
-- source:
--   https://en.wikipedia.org/wiki/Fermat%27s_Last_Theorem

import Mathlib.Data.Nat.Basic

theorem flt_five (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a ^ 5 + b ^ 5 ≠ c ^ 5 := by sorry
