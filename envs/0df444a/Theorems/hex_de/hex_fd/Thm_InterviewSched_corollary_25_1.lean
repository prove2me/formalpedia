-- Prove2me | Theorems.hex_de.hex_fd.Thm_InterviewSched_corollary_25_1
-- name    : InterviewSched.corollary_25_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:48.894677+00:00
-- url     : https://prove2.me/theorems/defdaccc-7e7d-5289-83bc-cda94a8fa5e2
-- title:
--   Corollary 25.1 — Under k-eventual-happiness, at t0 the applicants a_{m−k+2}, …, a_n have had no interview.
-- statement:
--   Corollary 25.1 (arXiv:2602.20358v2, p. 25). Bilaterally ex-ante equivalent, `m ≥ n`. Under k-eventual-happiness for applicants, if `t₀` exists then at (the beginning of) iteration `t₀` the applicants `a_{m−k+2}, …, a_n` have not interviewed with any position (1-based `i ≥ m − k + 2`, written `m + 2 ≤ i + k`).
--
--   Differences from the source:
--   - reading: standing assumptions of Section A.3: bilaterally ex-ante equivalent, m ≥ n; k ∈ ℕ → hypotheses BilaterallyExAnteEquiv, n ≤ m, 1 ≤ k; reason: the section preamble (p. 23) states them; k = 0 makes Definition 3.2 unsatisfiable at t = 0
--   - reading: "in iteration t₀ … (ai, pj) ∉ Zt₀" for m − k + 2 ≤ i ≤ n → (a_i, p_j) ∉ Z at the start of iteration t₀ (the state s_{t₀−1}); 1-based i ≥ m − k + 2 written m + 2 ≤ (i + 1) + k for the 0-based Fin index i; reason: Definition 3.3 counts unmatched positions at the beginning of iteration t₀; at the end of iteration t₀ applicant a_{m−k+2} may already have interviewed; the additive form avoids truncated subtraction
-- source:
--   arXiv:2602.20358v2, Corollary 25.1, p. 25 (PDF 25)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Corollary 25.1 (p. 25). Bilaterally ex-ante equivalent, `m ≥ n`. Under k-eventual-happiness for
applicants, if `t₀` exists then at (the beginning of) iteration `t₀` the applicants
`a_{m−k+2}, …, a_n` have not interviewed with any position (1-based `i ≥ m − k + 2`, written
`m + 2 ≤ i + k`). -/
theorem corollary_25_1 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m) (k : ℕ)
    (hk : 1 ≤ k) (ω : ValueTable n m) (hD : Alg1HappyApplicants I ω k) (t₀ : ℕ)
    (ht₀ : alg1T0 I ω k = some t₀) :
    ∀ (i : Fin n) (j : Fin m), m + 2 ≤ (i.val + 1) + k → (i, j) ∉ (alg1Trace I ω (t₀ - 1)).Z := by sorry

end InterviewSched
