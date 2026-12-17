-- Prove2me | Theorems.hex_fb.hex_b1.Thm_Young_Hybrid_fSep_eq_zero
-- name    : Young.Hybrid.fSep_eq_zero
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:05.657814+00:00
-- url     : https://prove2.me/theorems/fbb187ff-2a48-5617-90fc-a6202d23ab84
-- title:
--   Lemma fSep_eq_zero (module Separation)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem fSep_eq_zero {v ω₀ : ℝ → ℝ} (hv : tsupport v ⊆ Icc (1 / 2) 8)
--       (hω : tsupport ω₀ ⊆ Icc (1 / 2) 2) {R : ℝ} (hR : 0 < R) (s : ℂ) {z : ℂ} (hz : z ∉ boxSep) :
--       fSep v ω₀ R s z = 0
--   ```
--
--   It is used in the proofs of `Young.Hybrid.exists_family_kernel_bound`, `Young.Hybrid.separation`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Separation`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Separation.lean#L494-L547

import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

theorem Young.Hybrid.fSep_eq_zero {v ω₀ : ℝ → ℝ} (hv : tsupport v ⊆ Icc (1 / 2) 8)
    (hω : tsupport ω₀ ⊆ Icc (1 / 2) 2) {R : ℝ} (hR : 0 < R) (s : ℂ) {z : ℂ} (hz : z ∉ boxSep) :
    fSep v ω₀ R s z = 0 := by sorry
