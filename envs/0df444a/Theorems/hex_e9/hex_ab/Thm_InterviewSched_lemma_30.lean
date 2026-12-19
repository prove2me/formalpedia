-- Prove2me | Theorems.hex_e9.hex_ab.Thm_InterviewSched_lemma_30
-- name    : InterviewSched.lemma_30
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:29.132483+00:00
-- url     : https://prove2.me/theorems/e9ab9f0f-fcfe-5081-bf18-e86619287e94
-- title:
--   Lemma 30 — k = ⌈10 log₂ n⌉: P(every applicant with ≥ k interviews mutually interim-likes one of her (first k) interview partners) ≥ (1 − n⁻⁴)ⁿ.
-- statement:
--   Lemma 30 (arXiv:2602.20358v2, p. 30). Bilaterally ex-ante equivalent, `m ≥ n`, `k = ⌈10 log₂ n⌉`. With probability at least `(1 − 1/n⁴)ⁿ`, every applicant who has participated in `k` interviews and at least one of the positions of her first `k` interviews interim like each other (the event is measurable).
--
--   Differences from the source:
--   - reading: standing assumptions of Section A.3: bilaterally ex-ante equivalent, m ≥ n; k ∈ ℕ → hypotheses BilaterallyExAnteEquiv, n ≤ m, 1 ≤ k; reason: the section preamble (p. 23) states them; k = 0 makes Definition 3.2 unsatisfiable at t = 0
--   - encoding: the probability of the event → I.law of the event together with a MeasurableSet conjunct; reason: excludes the outer-measure value of a non-measurable set; I.law is the product of all priors (Section 2.2: interview results are independent samples)
--   - reading: "every applicant that has participated in k interviews, the applicant and at least one of her interviewing positions interim like each other" → for every applicant with k interviews, she and some position of her first k interviews interim like each other; reason: temporal reading, as in the proof ("among the first k columns")
-- source:
--   arXiv:2602.20358v2, Lemma 30, p. 30 (PDF 30)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 30 (p. 30). Bilaterally ex-ante equivalent, `m ≥ n`, `k = ⌈10 log₂ n⌉`. With probability at
least `(1 − 1/n⁴)ⁿ`, every applicant who has participated in `k` interviews and at least one of the
positions of her first `k` interviews interim like each other (the event is measurable). -/
theorem lemma_30 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m) (k : ℕ)
    (hk : k = kLog n) :
    MeasurableSet {ω | ∀ t (i : Fin n), appCount (alg1Trace I ω t).Z i = k →
        ∃ j, LikeEachOther I ω (alg1Trace I ω t).Z i j} ∧
      ENNReal.ofReal ((1 - 1 / (n : ℝ) ^ 4) ^ n) ≤ I.law {ω | ∀ t (i : Fin n), appCount (alg1Trace I ω t).Z i = k →
        ∃ j, LikeEachOther I ω (alg1Trace I ω t).Z i j} := by sorry

end InterviewSched
