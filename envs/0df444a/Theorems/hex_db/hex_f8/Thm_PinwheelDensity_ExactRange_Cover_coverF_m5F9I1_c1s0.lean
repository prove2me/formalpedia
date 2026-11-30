-- Prove2me | Theorems.hex_db.hex_f8.Thm_PinwheelDensity_ExactRange_Cover_coverF_m5F9I1_c1s0
-- name    : PinwheelDensity.ExactRange.Cover.coverF_m5F9I1_c1s0
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:13:33.463371+00:00
-- url     : https://prove2.me/theorems/dbf8eece-4fe3-4d87-970d-a1a32a84fb7e
-- title:
--   nine-task fold domain for $(m,B)=(5,13/15)$ — piece m5F9I1_c1s0
-- statement:
--   Let $B=13/15$, $m=5$, and let $R$ be the region of the statement (coordinatewise bounds within $(0,1/m]$). Every sorted density vector $d\in R$ with $d_1\ge\dots\ge d_9>0$ satisfying
--   $$
--   \sum_{i=1}^{8} d_i\le B\qquad\text{and}\qquad\sum_{i=1}^{9}d_i\le B+\tfrac12 d_1
--   $$
--   has RatSchedulable reciprocals.
--
--   These two conditions hold for every instance obtained by one fold of a ten-task instance of potential at most $B$: the potential does not increase, and the density is at most $B$ plus half the folded density. This statement is one piece of the nine-task covering behind the guarantee $S(m,B)$.
--
--   **Formalization Note** `Covered S ⟨9, Bn, Bd, true⟩ R` (the potential domain), where $S(r)$ = "if $\sum_i 1/r_i\le B+\tfrac12(1/r_1)$ then $r$ is RatSchedulable".
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3, Lemmas 5–6 and 11–12 (domain covering by periodic schedules); Arisan (paper 387), Theorems 1.2–1.3, Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck

namespace PinwheelDensity.ExactRange.Cover

theorem coverF_m5F9I1_c1s0 :
    Covered (fun r : List ℚ => (r.map fun x => 1 / x).sum ≤ ((13 : ℕ) : ℚ) / ((15 : ℕ) : ℚ) + (r.map fun x => 1 / x).headD 0 / 2 → RatSchedulable r)
    ⟨9, 13, 15, true⟩
    [(⟨19, 160, true⟩, ⟨3, 25, false⟩), (⟨1, 9, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨1, 9, false⟩, ⟨1, 5, false⟩), (⟨1, 10, true⟩, ⟨13, 120, false⟩), (⟨2, 21, false⟩, ⟨1, 5, false⟩), (⟨3, 32, false⟩, ⟨1, 5, false⟩), (⟨7, 80, true⟩, ⟨3, 31, true⟩), (⟨1, 14, true⟩, ⟨2, 21, true⟩)] := by sorry

end PinwheelDensity.ExactRange.Cover
