-- Prove2me | Theorems.hex_f4.hex_98.Thm_Young_Hybrid_norm_deltaLoc_inv_le
-- name    : Young.Hybrid.norm_deltaLoc_inv_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:48.776452+00:00
-- url     : https://prove2.me/theorems/f4985708-cb89-5210-890f-5ef81cc60aa2
-- title:
--   Lemma norm_deltaLoc_inv_le (module DeltaSep)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem norm_deltaLoc_inv_le {ε : ℝ} (hε : 0 < ε) {c p : ℕ} (hp : p.Prime) {s : ℂ}
--       (hs : ε ≤ s.re) : ‖(deltaLoc c s p)⁻¹‖ ≤ 2 * (1 - (2 : ℝ) ^ (-ε))⁻¹
--   ```
--
--   It is used in the proofs of `Young.Hybrid.norm_sepSum_le`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `DeltaSep`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DeltaSep.lean#L84-L113

import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.norm_deltaLoc_inv_le {ε : ℝ} (hε : 0 < ε) {c p : ℕ} (hp : p.Prime) {s : ℂ}
    (hs : ε ≤ s.re) : ‖(deltaLoc c s p)⁻¹‖ ≤ 2 * (1 - (2 : ℝ) ^ (-ε))⁻¹ := by sorry
