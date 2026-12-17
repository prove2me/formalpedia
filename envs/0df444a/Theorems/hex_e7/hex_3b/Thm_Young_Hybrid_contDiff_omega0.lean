-- Prove2me | Theorems.hex_e7.hex_3b.Thm_Young_Hybrid_contDiff_omega0
-- name    : Young.Hybrid.contDiff_omega0
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:18.547266+00:00
-- url     : https://prove2.me/theorems/e73bdb0e-c9aa-5292-ace0-749b300d9547
-- title:
--   Lemma contDiff_omega0 (module DyadicPartition)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem contDiff_omega0 : ContDiff ℝ ∞ omega0
--   ```
--
--   It is used in the proofs of `Young.Hybrid.exists_family_kernel_bound`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `DyadicPartition`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DyadicPartition.lean#L33-L36

import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

open Finset
open scoped ContDiff
open Young
open Young.Hybrid

theorem Young.Hybrid.contDiff_omega0 : ContDiff ℝ ∞ omega0 := by sorry
