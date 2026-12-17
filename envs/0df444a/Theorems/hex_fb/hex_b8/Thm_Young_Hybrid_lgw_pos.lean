-- Prove2me | Theorems.hex_fb.hex_b8.Thm_Young_Hybrid_lgw_pos
-- name    : Young.Hybrid.lgw_pos
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:58.224869+00:00
-- url     : https://prove2.me/theorems/fbb8439a-9d78-5126-a5e2-0d4cc28bf16c
-- title:
--   Lemma lgw_pos (module GaussWeight)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem lgw_pos (x : ℝ) : 0 < lgw x
--   ```
--
--   It is used in the proofs of `Young.Hybrid.summable_lgw_pairs`, `Young.Hybrid.trunc_le`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GaussWeight`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GaussWeight.lean#L32-L32

import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Mathlib

open Complex MeasureTheory
open Young
open Young.Hybrid

theorem Young.Hybrid.lgw_pos (x : ℝ) : 0 < lgw x := by sorry
