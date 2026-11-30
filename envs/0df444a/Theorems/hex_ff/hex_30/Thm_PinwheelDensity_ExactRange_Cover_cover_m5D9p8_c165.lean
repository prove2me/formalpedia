-- Prove2me | Theorems.hex_ff.hex_30.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D9p8_c165
-- name    : PinwheelDensity.ExactRange.Cover.cover_m5D9p8_c165
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:48:32.514118+00:00
-- url     : https://prove2.me/theorems/ff307cea-0ef1-5730-9456-254228396b22
-- title:
--   density domain $\mathcal D^{(5)}_{9}$, density $\le 13/15$ — piece m5D9p8_c165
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

theorem cover_m5D9p8_c165 :
    Covered RatSchedulable
    ⟨9, 13, 15, false⟩
    [(⟨309, 1600, true⟩, ⟨31, 160, false⟩), (⟨3, 20, true⟩, ⟨1, 5, false⟩), (⟨11, 90, true⟩, ⟨1, 5, false⟩), (⟨11, 162, true⟩, ⟨2, 17, true⟩), (⟨43, 432, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 11, true⟩), (⟨1, 27, true⟩, ⟨11, 168, false⟩), (⟨5, 192, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 82, false⟩)] := by sorry

end PinwheelDensity.ExactRange.Cover
