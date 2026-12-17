-- Prove2me | Theorems.hex_f6.hex_5b.Thm_Young_Hybrid_contDiff_fSep
-- name    : Young.Hybrid.contDiff_fSep
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:22:01.314928+00:00
-- url     : https://prove2.me/theorems/f65b3d05-1ce4-53f6-bf6e-907709ded0fb
-- title:
--   Lemma contDiff_fSep (module Separation)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem contDiff_fSep {v ω₀ : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hω₀ : ContDiff ℝ ∞ ω₀)
--       (hω : tsupport ω₀ ⊆ Icc (1 / 2) 2) (R : ℝ) (s : ℂ) : ContDiff ℝ ∞ (fSep v ω₀ R s)
--   ```
--
--   It is used in the proofs of `Young.Hybrid.exists_family_kernel_bound`, `Young.Hybrid.separation`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Separation`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Separation.lean#L440-L444

import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

theorem Young.Hybrid.contDiff_fSep {v ω₀ : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hω₀ : ContDiff ℝ ∞ ω₀)
    (hω : tsupport ω₀ ⊆ Icc (1 / 2) 2) (R : ℝ) (s : ℂ) : ContDiff ℝ ∞ (fSep v ω₀ R s) := by sorry
