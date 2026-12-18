-- Prove2me | Theorems.hex_fe.hex_55.Thm_InterviewSched_theorem_51
-- name    : InterviewSched.theorem_51
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:31.493287+00:00
-- url     : https://prove2.me/theorems/fe5520c6-3666-50e4-b58c-c8a589b02c7a
-- title:
--   Theorem 51 — Positions view applicants as ex-ante almost equivalent (small φU, φL) ⇒ Algorithm 1 (unmodified) terminates interim stable and E[interviews] ≤ 4m/(1…
-- statement:
--   Theorem 51 (arXiv:2602.20358v2, p. 54). For sufficiently small `φU, φL > 0`: whenever the `m` positions view the `n` applicants as ex-ante almost equivalent with parameters `φU, φL`, the original Algorithm 1 terminates with an interim-stable matching and performs at most `4m / (1 − 2φU)` interviews in expectation.
--
--   Differences from the source:
--   - reading: "for sufficiently small φU > 0 and φL > 0" → ∃ φ₀ > 0, ∀ φU, φL ∈ (0, φ₀), uniformly in n, m and the instance; reason: the usual meaning of "sufficiently small"
--   - encoding: "terminates" → Terminates: the run from the empty start has stopped after 2nm + m iterations (and T ≤ 2nm + m); reason: every iteration adds a new interview, a new rejection, or matches an unmatched position; an explicit bound is a stronger form of termination
--   - encoding: the expected number of interviews (rounds) → the lower Lebesgue integral ∫⁻ of the ℕ-valued count under the product law I.law, together with a Measurable conjunct for the count; reason: the count is bounded by nm, so for a measurable count ∫⁻ is its expectation; the conjunct rules out the lower-integral value of a non-measurable function
-- source:
--   arXiv:2602.20358v2, Theorem 51, p. 54 (PDF 54)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Theorem 51 (p. 54). For sufficiently small `φU, φL > 0`: whenever the `m` positions view the `n`
applicants as ex-ante almost equivalent with parameters `φU, φL`, the original Algorithm 1
terminates with an interim-stable matching and performs at most `4m / (1 − 2φU)` interviews in
expectation. -/
theorem theorem_51 :
    ∃ φ₀ : ℝ, 0 < φ₀ ∧ ∀ φU φL : ℝ, 0 < φU → φU < φ₀ → 0 < φL → φL < φ₀ →
      ∀ (n m : ℕ) (I : Instance n m), I.PositionsAlmostEquiv φU φL →
        (∀ ω, Terminates I ω State.empty ∧ IsInterimStable I ω (alg1 I ω).Z (alg1 I ω).μ) ∧
          Measurable (fun ω => (alg1 I ω).Z.card) ∧
          ∫⁻ ω, ((alg1 I ω).Z.card : ℝ≥0∞) ∂I.law ≤ ENNReal.ofReal (4 * m / (1 - 2 * φU)) := by sorry

end InterviewSched
