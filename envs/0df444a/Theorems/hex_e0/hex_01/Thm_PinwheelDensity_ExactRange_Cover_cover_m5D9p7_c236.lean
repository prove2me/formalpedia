-- Prove2me | Theorems.hex_e0.hex_01.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D9p7_c236
-- name    : PinwheelDensity.ExactRange.Cover.cover_m5D9p7_c236
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T21:54:53.862444+00:00
-- url     : https://prove2.me/theorems/e0014d2b-d9f0-5bea-b686-7ff225519a2d
-- title:
--   density domain $\mathcal D^{(5)}_{9}$, density $\le 13/15$ — piece m5D9p7_c236
-- statement:
--   Let $n=9$, $m=5$, $B=13/15$, and let $R$ be the region of the statement (lower and upper bounds for each coordinate, all within $(0,1/m]$). Every sorted density vector $d$ with
--   $$
--   d_1\ge d_2\ge\dots\ge d_n>0,\qquad \sum_{i=1}^n d_i\le B,\qquad d\in R,
--   $$
--   has RatSchedulable reciprocals $(1/d_1,\dots,1/d_n)$.
--
--   This is one piece of the covering of the density domain $\mathcal D^{(m)}_n$ by finitely many periodic schedules. That covering shows that real-valued instances of dimension $n$ with all periods at least $m$ and density at most $B$ are schedulable (the density-domain lemmas of resource 885, Lemmas 5 and 11, for these parameters).
--
--   **Formalization Note** `Covered RatSchedulable ⟨n, Bn, Bd, false⟩ R`.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3, Lemmas 5–6 and 11–12 (domain covering by periodic schedules); Arisan (paper 387), Theorems 1.2–1.3, Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck

namespace PinwheelDensity.ExactRange.Cover

theorem cover_m5D9p7_c236 :
    Covered RatSchedulable
    ⟨9, 13, 15, false⟩
    [(⟨299, 1600, true⟩, ⟨3, 16, false⟩), (⟨5, 33, true⟩, ⟨1, 5, false⟩), (⟨1, 7, false⟩, ⟨1, 5, false⟩), (⟨1, 14, true⟩, ⟨5, 44, false⟩), (⟨0, 1, true⟩, ⟨11, 112, false⟩), (⟨19, 400, true⟩, ⟨1, 5, false⟩), (⟨23, 558, true⟩, ⟨5, 78, false⟩), (⟨23, 720, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 91, false⟩)] := by sorry

end PinwheelDensity.ExactRange.Cover
