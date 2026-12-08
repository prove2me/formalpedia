-- Prove2me | Theorems.hex_ea.hex_a9.Thm_RRV16_theorem_3_4
-- name    : RRV16.theorem_3_4
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-08T18:24:57.627558+00:00
-- url     : https://prove2.me/theorems/eaa9fb11-4c6e-514e-8557-c8498c197bad
-- title:
--   Theorem 3.4 — Basic adaptive composition
-- statement:
--   The sum of the realized pure-DP parameters bounds the absolute privacy loss. Checking that sum before each release gives a valid filter for any nonnegative global budget and failure allowance.
-- source:
--   Rogers, Roth, Ullman and Vadhan, arXiv:1605.08294v3, §3.3, Theorem 3.4. https://arxiv.org/pdf/1605.08294

import Definitions.hex_43.hex_83.Def_RRV16_Interaction

namespace RRV16

theorem theorem_3_4 (k : ℕ) (E δ : ℝ) (hE : 0 ≤ E) (hδ : 0 ≤ δ) :
    IsOdometer k δ (fun es => ↑es.sum) ∧ IsFilter k E δ (fun es => es.sum ≤ E) := by sorry

end RRV16
