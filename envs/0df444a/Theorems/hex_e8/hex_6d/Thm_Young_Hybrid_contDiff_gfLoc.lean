-- Prove2me | Theorems.hex_e8.hex_6d.Thm_Young_Hybrid_contDiff_gfLoc
-- name    : Young.Hybrid.contDiff_gfLoc
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:10.211245+00:00
-- url     : https://prove2.me/theorems/e86d7408-1130-57b5-aafc-a99fb2d1d5c7
-- title:
--   Lemma contDiff_gfLoc (module ArchSep)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem contDiff_gfLoc {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) {φ : ℝ → ℝ}
--       (hφ : ContDiff ℝ ∞ φ) (T' : ℝ) : ContDiff ℝ ∞ (gfLoc s φ T')
--   ```
--
--   It is used in the proofs of `Young.Hybrid.archSep`, `Young.Hybrid.continuous_fourier_gfLoc`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ArchSep`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ArchSep.lean#L159-L163

import Definitions.hex_21.hex_9f.Def_Young_Hybrid_ArchSep
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

theorem Young.Hybrid.contDiff_gfLoc {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (T' : ℝ) : ContDiff ℝ ∞ (gfLoc s φ T') := by sorry
