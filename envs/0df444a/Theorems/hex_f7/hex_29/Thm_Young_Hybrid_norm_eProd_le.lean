-- Prove2me | Theorems.hex_f7.hex_29.Thm_Young_Hybrid_norm_eProd_le
-- name    : Young.Hybrid.norm_eProd_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:42.414363+00:00
-- url     : https://prove2.me/theorems/f7291dfa-1acc-5726-b904-971d4ffb7645
-- title:
--   |P(s)| <= C_eps on Re s >= eps
-- statement:
--   **$|P(s)| \le  C_\varepsilon $ on $Re s \ge  \varepsilon $.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ZSeries`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ZSeries.lean#L193-L205

import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex Filter Topology
open Young
open Young.Hybrid

theorem Young.Hybrid.norm_eProd_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ s : ℂ, ε ≤ s.re → ‖eProd s‖ ≤ C := by sorry
