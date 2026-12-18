-- Prove2me | Theorems.hex_f8.hex_e5.Thm_InterviewSched_lemma_37
-- name    : InterviewSched.lemma_37
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:34.649769+00:00
-- url     : https://prove2.me/theorems/f8e5c544-222e-5ddc-bb34-031d9c24c971
-- title:
--   Lemma 37 — m ≥ n + ⌈10 log₂ n⌉ − 1 ⇒ E[# interviews of Algorithm 1] ≤ 2n + O(log³ n).
-- statement:
--   Lemma 37 (arXiv:2602.20358v2, p. 36). For bilaterally ex-ante equivalent instances with `m ≥ n + ⌈10 log₂ n⌉ − 1`, the expected number of interviews of Algorithm 1 is `2n + O(log³ n)` (upper bound; constants uniform in `m` and the instance).
--
--   Differences from the source:
--   - reading: "E[number of interviews] is 2·n + O(log³ n)" → ∃ C > 0, ∃ N, ∀ n ≥ N, ∀ m with m ≥ n + ⌈10 log₂ n⌉ − 1, every instance of the class: E[number of interviews] ≤ 2n + C·(log₂ n)³; reason: upper-bound reading used by the proofs (Lemmas 36-37 bound E[Y] from above; p. 3 "the upper bound of about 2 interviews per applicant"); C and N uniform in m and the instance; log base 2 (footnote 5)
--   - encoding: the expected number of interviews (rounds) → the lower Lebesgue integral ∫⁻ of the ℕ-valued count under the product law I.law, together with a Measurable conjunct for the count; reason: the count is bounded by nm, so for a measurable count ∫⁻ is its expectation; the conjunct rules out the lower-integral value of a non-measurable function
-- source:
--   arXiv:2602.20358v2, Lemma 37, p. 36 (PDF 36)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 37 (p. 36). For bilaterally ex-ante equivalent instances with `m ≥ n + ⌈10 log₂ n⌉ − 1`,
the expected number of interviews of Algorithm 1 is `2n + O(log³ n)` (upper bound; constants uniform
in `m` and the instance). -/
theorem lemma_37 :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n + kLog n ≤ m + 1 →
      ∀ I : Instance n m, I.BilaterallyExAnteEquiv →
      Measurable (fun ω => (alg1 I ω).Z.card) ∧
        ∫⁻ ω, ((alg1 I ω).Z.card : ℝ≥0∞) ∂I.law ≤
          ENNReal.ofReal (2 * n + C * Real.logb 2 n ^ 3) := by sorry

end InterviewSched
