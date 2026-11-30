-- Prove2me | Theorems.hex_f0.hex_99.Thm_XerothNullConeChecks_multicut_amplitude_tail_bound
-- name    : XerothNullConeChecks.multicut_amplitude_tail_bound
-- status  : Proved
-- author  : @Xeroth
-- created : 2026-11-28T23:41:20.599335+00:00
-- url     : https://prove2.me/theorems/f0992b60-ad97-5bea-ad24-c8caa843d9e4
-- title:
--   Bound for the cumulative amplitude error on a finite set of cuts
-- statement:
--   For external Hilbert-space states and a finite sequence of unitary propagators with contractive cut operations, the amplitude error is bounded by the outgoing-state norm times the sum of the omitted norms on the untruncated propagated states. Orthogonal cut projections in the paper satisfy the stated contractivity. The state-error induction is also present in the earlier solution by scuba8684 (submission fc7fd46a-f730-4e69-8db5-95adb60888a9) for a qualitative convergence target. This statement retains the quantitative amplitude inequality.
-- source:
--   V. Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, Section 4.4, p. 33, Eq. (4.31), https://arxiv.org/html/2611.34924v1#S4.E31

import Mathlib

theorem XerothNullConeChecks.multicut_amplitude_tail_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : ℕ → E ≃ₗᵢ[ℂ] E) (P : ℕ → E →L[ℂ] E)
    (hP : ∀ j z, ‖P j z‖ ≤ ‖z‖) (last : E ≃ₗᵢ[ℂ] E) (φ ψ : E) (n : ℕ) :
    let full : ℕ → E := Nat.rec ψ (fun j x => U j x)
    let cut : ℕ → E := Nat.rec ψ (fun j x => P j (U j x))
    ‖inner ℂ φ (last (full n)) - inner ℂ φ (last (cut n))‖ ≤
      ‖φ‖ * ∑ j ∈ Finset.range n, ‖full (j + 1) - P j (full (j + 1))‖ := by sorry
