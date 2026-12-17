-- Prove2me | Theorems.hex_fa.hex_a7.Thm_Young_Hybrid_norm_sepSum_le
-- name    : Young.Hybrid.norm_sepSum_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:49.080937+00:00
-- url     : https://prove2.me/theorems/faa78f40-5a5b-5ed5-8ecc-f5c1754c227c
-- title:
--   The separating sum is small
-- statement:
--   **The separating sum is small**: $\ll _\varepsilon  a^\varepsilon $ on $Re s \ge  \varepsilon $.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `DeltaSep`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DeltaSep.lean#L121-L145

import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.norm_sepSum_le {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c a b : ℕ), a ≠ 0 → ∀ s : ℂ, ε ≤ s.re →
      ‖∑ T ∈ (a.primeFactors ∩ b.primeFactors).powerset,
          ∏ p ∈ T, ((deltaLoc c s p)⁻¹ - 1)‖ ≤ K * (a : ℝ) ^ ε := by sorry
