-- Prove2me | Theorems.hex_e9.hex_92.Thm_DistPrefMarket_proposition_4
-- name    : DistPrefMarket.proposition_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:38:15.036998+00:00
-- url     : https://prove2.me/theorems/e992c41a-7f84-5e6b-9125-2f6f01ab95b6
-- title:
--   Proposition 4 — pointwise score-profile preferences
-- statement:
--   The incomplete pointwise preference on descending score profiles satisfies upper bound, maximizer, and coherence.
--
--   Differences from the source:
--   - none.
-- source:
--   arXiv:2602.08035v3, Proposition 4, p. 25, PDF 25

import Definitions.hex_cf.hex_c6.Def_DistPrefMarket_IndexPreference

namespace DistPrefMarket

/-- Proposition 4 (arXiv:2602.08035v3, p. 25): the incomplete pointwise sorted-score
preference has all three structural properties. -/
theorem proposition_4 {Student : Type*} [Fintype Student] [DecidableEq Student]
    [Nonempty Student] (M : SchoolModel Student) (f : Student → ℝ)
    (hpref : ∀ A B, M.pref A B ↔ PointwisePreference M.q f A B) :
    HasUpperBound M ∧ HasMaximizer M ∧ HasCoherence M := by sorry

end DistPrefMarket
