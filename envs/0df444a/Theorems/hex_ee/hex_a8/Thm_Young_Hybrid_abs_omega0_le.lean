-- Prove2me | Theorems.hex_ee.hex_a8.Thm_Young_Hybrid_abs_omega0_le
-- name    : Young.Hybrid.abs_omega0_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:55.804666+00:00
-- url     : https://prove2.me/theorems/eea89001-c3b1-5230-b661-19e722ae2db6
-- title:
--   Lemma abs_omega0_le (module DyadicPartition)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem abs_omega0_le (x : ℝ) : |omega0 x| ≤ 1
--   ```
--
--   It is used in the proofs of `Young.Hybrid.norm_pieceP_far`, `Young.Hybrid.norm_pieceTerm_le`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `DyadicPartition`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DyadicPartition.lean#L50-L56

import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

open Finset
open scoped ContDiff
open Young
open Young.Hybrid

theorem Young.Hybrid.abs_omega0_le (x : ℝ) : |omega0 x| ≤ 1 := by sorry
