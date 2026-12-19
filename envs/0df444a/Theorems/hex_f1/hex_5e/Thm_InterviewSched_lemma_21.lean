-- Prove2me | Theorems.hex_f1.hex_5e.Thm_InterviewSched_lemma_21
-- name    : InterviewSched.lemma_21
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:30.601821+00:00
-- url     : https://prove2.me/theorems/f15e9dbc-4751-5625-bf31-63ede476cab5
-- title:
--   Lemma 21 — Once pj is tentatively matched to an applicant with whom it mutually interim-likes, pj never conducts another interview.
-- statement:
--   Lemma 21 (arXiv:2602.20358v2, p. 23). Positions view applicants as ex-ante equivalent. If `a_i` and `p_j` interim like each other and are tentatively matched after iteration `t`, then `p_j` interviews no applicant in any iteration after `t`.
--
--   Differences from the source:
--   - reading: "tentatively matched at iteration t" → µ(a_i) = p_j in the state after iteration t; reason: Z_t is saved at the end of iteration t (line 16)
-- source:
--   arXiv:2602.20358v2, Lemma 21, p. 23 (PDF 23)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 21 (p. 23). Positions view applicants as ex-ante equivalent. If `a_i` and `p_j` interim
like each other and are tentatively matched after iteration `t`, then `p_j` interviews no applicant
in any iteration after `t`. -/
theorem lemma_21 {n m : ℕ} (I : Instance n m) (hI : I.PositionsExAnteEquiv) (ω : ValueTable n m)
    (t : ℕ) (i : Fin n) (j : Fin m) (hlike : LikeEachOther I ω (alg1Trace I ω t).Z i j)
    (hmatch : (alg1Trace I ω t).μ i = some j) :
    ∀ t', t < t' → ∀ i' : Fin n, ¬ Alg1InterviewAt I ω t' i' j := by sorry

end InterviewSched
