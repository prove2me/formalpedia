-- Prove2me | Theorems.hex_fc.hex_88.Thm_ElliottHalberstam_sum_card_divisors_le
-- name    : ElliottHalberstam.sum_card_divisors_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:28:37.259302+00:00
-- url     : https://prove2.me/theorems/fc887f3a-8def-596f-940f-f30c20fbc473
-- title:
--   Average order of the divisor function: Σ_{u ≤ N} d(u) ≤ N(1 + log N)
-- statement:
--   For every natural number $N$,
--   $$\sum_{u=1}^{N} d(u) \le N\,(1 + \log N),$$
--   where $d(u)$ is the number of divisors of $u$.
--
--   _Role:_ the classical bound for the divisor sum, used when counting pairs of prime powers in residue classes.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/DivisorBounds.lean#L62-L87

import Mathlib

open Finset

theorem ElliottHalberstam.sum_card_divisors_le (N : ℕ) :
    ((∑ u ∈ Icc 1 N, #u.divisors : ℕ) : ℝ) ≤ N * (1 + Real.log N) := by sorry
