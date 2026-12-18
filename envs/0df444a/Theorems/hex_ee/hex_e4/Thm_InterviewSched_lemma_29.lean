-- Prove2me | Theorems.hex_ee.hex_e4.Thm_InterviewSched_lemma_29
-- name    : InterviewSched.lemma_29
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:07.374489+00:00
-- url     : https://prove2.me/theorems/eee4cad3-81a1-5776-97db-35deb3288b79
-- title:
--   Lemma 29 — Non-k-bad ⇒ every applicant has at most k interviews in the whole run.
-- statement:
--   Lemma 29 (arXiv:2602.20358v2, p. 29). Bilaterally ex-ante equivalent, `n ≤ m < n + k − 1`. If the realization is not k-bad, every applicant participates in at most `k` interviews.
--
--   Differences from the source:
--   - reading: the after-t₀ analysis "assume[s] that n + k − 1 > m" (Remark, p. 25) and m ≥ n (Section A.3) → hypotheses n ≤ m, m + 1 < n + k and 1 ≤ k; reason: standing assumptions of Section A.3.3 copied into the statement, not new premises; k ∈ ℕ with the paper's k ≥ 1
-- source:
--   arXiv:2602.20358v2, Lemma 29, p. 29 (PDF 29)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 29 (p. 29). Bilaterally ex-ante equivalent, `n ≤ m < n + k − 1`. If the realization is
not k-bad, every applicant participates in at most `k` interviews. -/
theorem lemma_29 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m) (k : ℕ)
    (hk : 1 ≤ k) (hmk : m + 1 < n + k) (ω : ValueTable n m) (hgood : ¬ Alg1KBad I ω k) :
    ∀ i : Fin n, appCount (alg1 I ω).Z i ≤ k := by sorry

end InterviewSched
