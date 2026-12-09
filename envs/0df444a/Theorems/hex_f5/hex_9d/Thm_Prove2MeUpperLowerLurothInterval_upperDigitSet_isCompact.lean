-- Prove2me | Theorems.hex_f5.hex_9d.Thm_Prove2MeUpperLowerLurothInterval_upperDigitSet_isCompact
-- name    : Prove2MeUpperLowerLurothInterval.upperDigitSet_isCompact
-- status  : Proved
-- author  : @もち
-- created : 2026-12-09T10:29:19.713886+00:00
-- url     : https://prove2.me/theorems/f59d0e78-f11e-5dff-b84c-27c837a844d1
-- title:
--   upperDigitSet k is compact
-- statement:
--   For $k \ge 2$, $\mathrm{upperDigitSet}(k)$ is a compact subset of $\mathbb{R}$, as the continuous image of the product space $\{2, \dots, k\}^{\mathbb{N}}$.
-- source:
--   Gravgaard–Lee, Conjecture 2.6 (Section 2, compactness of A)

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
open Prove2MeUpperLowerLurothInterval

theorem Prove2MeUpperLowerLurothInterval.upperDigitSet_isCompact (k : ℕ) (hk : 2 ≤ k) : IsCompact (upperDigitSet k) := by sorry
