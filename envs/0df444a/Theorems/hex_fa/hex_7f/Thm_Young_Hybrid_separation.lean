-- Prove2me | Theorems.hex_fa.hex_7f.Thm_Young_Hybrid_separation
-- name    : Young.Hybrid.separation
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:22:21.455103+00:00
-- url     : https://prove2.me/theorems/fa7f8a92-8269-5d96-b97e-3929fc56efd7
-- title:
--   Lemma 5.2' (the analytic content)
-- statement:
--   **Lemma 5.2′ (the analytic content)**: the separated weight $fSep$ is smooth, vanishes off the fixed box $boxSep$, equals the inverse Fourier transform of its Fourier transform, and $(1 + \|w\|)^4 |𝓕 fSep(w)| \le  C (1 + |s|)^4$, uniformly in $R > 0$ and $0 \le  Re s \le  2$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Separation`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Separation.lean#L638-L670

import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

theorem Young.Hybrid.separation {v ω₀ : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hvs : tsupport v ⊆ Icc (1 / 2) 8)
    (hω₀ : ContDiff ℝ ∞ ω₀) (hω : tsupport ω₀ ⊆ Icc (1 / 2) 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 2 →
      Integrable (𝓕 (fSep v ω₀ R s)) ∧
      (∀ z, fSep v ω₀ R s z = ∫ w, 𝐞 (inner ℝ w z) • 𝓕 (fSep v ω₀ R s) w) ∧
      ∀ w, (1 + ‖w‖) ^ 4 * ‖𝓕 (fSep v ω₀ R s) w‖ ≤ C * (1 + ‖s‖) ^ 4 := by sorry
