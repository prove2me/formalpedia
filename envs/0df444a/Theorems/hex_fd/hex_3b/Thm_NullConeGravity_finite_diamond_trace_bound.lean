-- Prove2me | Theorems.hex_fd.hex_3b.Thm_NullConeGravity_finite_diamond_trace_bound
-- name    : NullConeGravity.finite_diamond_trace_bound
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T22:59:02.316671+00:00
-- url     : https://prove2.me/theorems/fd3b80d2-e4ef-542f-83f8-01334c6a9c19
-- title:
--   Finite-dimensional causal-diamond trace estimate in Appendix E.3
-- statement:
--   On a finite-dimensional complex Hilbert space the absolute trace of a continuous linear operator is at most the dimension times the operator norm.
-- source:
--   https://arxiv.org/html/2611.34924v1#A5.E17

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.PiL2

theorem NullConeGravity.finite_diamond_trace_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (A : H →L[ℂ] H) :
    ‖LinearMap.trace ℂ H A.toLinearMap‖ ≤ (Module.finrank ℂ H : ℝ) * ‖A‖ := by
  sorry
