-- Prove2me | Theorems.hex_e0.hex_9e.Thm_ElliottHalberstam_sum_inv_le_one_add_log
-- name    : ElliottHalberstam.sum_inv_le_one_add_log
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:39:16.854966+00:00
-- url     : https://prove2.me/theorems/e09e8f76-0bc0-54d3-ba20-a0629a20968a
-- title:
--   Σ_{n ≤ N} 1/n ≤ 1 + log N
-- statement:
--   For every natural number $N \ge 1$,
--   $$\sum_{n=1}^{N}\frac1n \le 1 + \log N .$$
--
--   _Role:_ the harmonic sum bound used for the decoupling constant.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Decoupling.lean#L149-L163

import Mathlib
import Definitions.hex_b0.hex_db.Def_EH_Decoupling

open Finset
open ElliottHalberstam
variable {P : ℕ} [NeZero P]
omit [NeZero P] in

theorem ElliottHalberstam.sum_inv_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Ico 1 (N + 1), (1 : ℝ) / n ≤ 1 + Real.log N := by sorry
