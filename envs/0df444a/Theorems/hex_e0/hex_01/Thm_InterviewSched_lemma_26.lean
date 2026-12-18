-- Prove2me | Theorems.hex_e0.hex_01.Thm_InterviewSched_lemma_26
-- name    : InterviewSched.lemma_26
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:55.32119+00:00
-- url     : https://prove2.me/theorems/e00160ea-6d73-5daf-a65b-4f48ba02519f
-- title:
--   Lemma 26 — On a non-k-bad realization, at most k(k − 1) applicants interview from t0 on.
-- statement:
--   Lemma 26 (arXiv:2602.20358v2, p. 26). Bilaterally ex-ante equivalent, `n ≤ m < n + k − 1`. If the realization is not k-bad, the number `r` of applicants that interview in some iteration `t ≥ t₀` is at most `k(k − 1)`.
--
--   Differences from the source:
--   - reading: the after-t₀ analysis "assume[s] that n + k − 1 > m" (Remark, p. 25) and m ≥ n (Section A.3) → hypotheses n ≤ m, m + 1 < n + k and 1 ≤ k; reason: standing assumptions of Section A.3.3 copied into the statement, not new premises; k ∈ ℕ with the paper's k ≥ 1
--   - reading: "before time t₀" / "until iteration t₀" / "from t₀ onward" → BeforeT0: iterations t < t₀ (every iteration if t₀ is undefined); FromT0: iterations t ≥ t₀; reason: Definition 3.3 (t₀ undefined when never reached) and the split Y = Y₁ + Y₂ in the proof of Lemma 36
-- source:
--   arXiv:2602.20358v2, Lemma 26, p. 26 (PDF 26)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 26 (p. 26). Bilaterally ex-ante equivalent, `n ≤ m < n + k − 1`. If the realization is not
k-bad, the number `r` of applicants that interview in some iteration `t ≥ t₀` is at most
`k(k − 1)`. -/
theorem lemma_26 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m) (k : ℕ)
    (hk : 1 ≤ k) (hmk : m + 1 < n + k) (ω : ValueTable n m) (hgood : ¬ Alg1KBad I ω k) :
    (Finset.univ.filter fun i : Fin n =>
      ∃ t j, FromT0 (alg1T0 I ω k) t ∧ Alg1InterviewAt I ω t i j).card ≤ k * (k - 1) := by sorry

end InterviewSched
