-- Prove2me | Theorems.hex_fe.hex_e0.Thm_Young_Hybrid_norm_gammaFac_le_large
-- name    : Young.Hybrid.norm_gammaFac_le_large
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:44.227479+00:00
-- url     : https://prove2.me/theorems/fee001c7-6921-5404-9fcc-6ce20945f514
-- title:
--   The gamma factor for 1/2 <= Re s <= A
-- statement:
--   **The gamma factor for $1/2 \le  Re s \le  A$.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GammaLarge`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GammaLarge.lean#L167-L198

import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

open Complex
open Young
open Young.Hybrid

theorem Young.Hybrid.norm_gammaFac_le_large {A : ℝ} (hA : 1 / 2 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ y r : ℝ, 1 / 2 ≤ σ → σ ≤ A →
      ‖gammaFac (σ + y * I) r‖ ≤ C * ((1 + |y|) * (1 + |r|)) ^ (2 * σ - 1) := by sorry
