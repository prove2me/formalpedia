-- Prove2me | Theorems.hex_e4.hex_79.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D9p7_c202
-- name    : PinwheelDensity.ExactRange.Cover.cover_m5D9p7_c202
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T21:53:46.367981+00:00
-- url     : https://prove2.me/theorems/e479a637-20ab-5be7-9135-0e9ed689ae72
-- title:
--   density domain $\mathcal D^{(5)}_{9}$, density $\le 13/15$ — piece m5D9p7_c202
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

theorem cover_m5D9p7_c202 :
    Covered RatSchedulable
    ⟨9, 13, 15, false⟩
    [(⟨297, 1600, true⟩, ⟨149, 800, false⟩), (⟨7, 50, true⟩, ⟨1, 5, false⟩), (⟨5, 36, true⟩, ⟨1, 5, false⟩), (⟨5, 44, true⟩, ⟨2, 15, false⟩), (⟨0, 1, true⟩, ⟨11, 112, false⟩), (⟨19, 400, true⟩, ⟨1, 5, false⟩), (⟨23, 558, true⟩, ⟨5, 78, false⟩), (⟨23, 720, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩)] := by sorry

end PinwheelDensity.ExactRange.Cover
