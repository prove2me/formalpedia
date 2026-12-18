-- Prove2me | Theorems.hex_e5.hex_01.Thm_InterviewSched_lemma_35
-- name    : InterviewSched.lemma_35
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:50.903122+00:00
-- url     : https://prove2.me/theorems/e501a088-f68f-513a-9571-93016f795af2
-- title:
--   Lemma 35 — For all large n, k = ⌈10 log₂ n⌉, d = k³: P(d-positions unhappy at t0) ≥ 1 − 3/n⁹.
-- statement:
--   Lemma 35 (arXiv:2602.20358v2, p. 32). For every large enough `n`, with `k = ⌈10 log₂ n⌉` and `d = k³`, for every bilaterally ex-ante equivalent instance with `n ≤ m < n + k − 1`, the run of Algorithm 1 is d-positions unhappy with probability at least `1 − 3/n⁹`.
--
--   Differences from the source:
--   - reading: "for every large enough n" → ∃ N, ∀ n ≥ N, uniform in m and in the instance; reason: the proof's threshold depends only on n
--   - reading: m unrestricted in the statement → hypothesis n ≤ m < n + ⌈10 log₂ n⌉ − 1 (written m + 1 < n + k); reason: Remark, p. 25: the after-t₀ analysis assumes n + k − 1 > m, "since otherwise the algorithm never reaches this phase"; Lemma 9 uses it in this range
--   - encoding: the probability of the event → I.law of the event together with a MeasurableSet conjunct; reason: excludes the outer-measure value of a non-measurable set; I.law is the product of all priors (Section 2.2: interview results are independent samples)
-- source:
--   arXiv:2602.20358v2, Lemma 35, p. 32 (PDF 32)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 35 (p. 32). For every large enough `n`, with `k = ⌈10 log₂ n⌉` and `d = k³`, for every
bilaterally ex-ante equivalent instance with `n ≤ m < n + k − 1`, the run of Algorithm 1 is
d-positions unhappy with probability at least `1 − 3/n⁹`. -/
theorem lemma_35 :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n ≤ m → m + 1 < n + kLog n → ∀ I : Instance n m,
      I.BilaterallyExAnteEquiv →
      MeasurableSet {ω | Alg1PositionsUnhappy I ω (kLog n) (kLog n ^ 3)} ∧
        ENNReal.ofReal (1 - 3 / (n : ℝ) ^ 9) ≤ I.law {ω | Alg1PositionsUnhappy I ω (kLog n) (kLog n ^ 3)} := by sorry

end InterviewSched
