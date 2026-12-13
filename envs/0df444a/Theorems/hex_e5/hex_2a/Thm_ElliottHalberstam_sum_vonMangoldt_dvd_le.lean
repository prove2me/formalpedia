-- Prove2me | Theorems.hex_e5.hex_2a.Thm_ElliottHalberstam_sum_vonMangoldt_dvd_le
-- name    : ElliottHalberstam.sum_vonMangoldt_dvd_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:47:13.615721+00:00
-- url     : https://prove2.me/theorems/e52a36bb-47b3-5b19-b424-1a743246d811
-- title:
--   Σ_{n ≤ N, p | n} Λ(n) ≤ log N for a prime p
-- statement:
--   For a prime $p$ and $N \in \mathbb{N}$,
--   $$\sum_{\substack{n \le N\\ p \mid n}}\Lambda(n) \le \log N .$$
--
--   _Role:_ bounds the contribution of powers of one prime.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/PrimePowers.lean#L19-L41

import Mathlib

open Finset ArithmeticFunction

theorem ElliottHalberstam.sum_vonMangoldt_dvd_le {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ n ∈ Ioc 0 N with p ∣ n, Λ n ≤ Real.log N := by sorry
