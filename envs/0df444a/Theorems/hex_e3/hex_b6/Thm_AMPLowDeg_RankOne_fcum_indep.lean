-- Prove2me | Theorems.hex_e3.hex_b6.Thm_AMPLowDeg_RankOne_fcum_indep
-- name    : AMPLowDeg.RankOne.fcum_indep
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:22:13.749617+00:00
-- url     : https://prove2.me/theorems/e3b6343b-7cc5-5cb8-95a6-56bdcbabce61
-- title:
--   Formal cumulants vanish on independent blocks
-- statement:
--   Let $m$ be a functional on the subsets of a finite set $S$ with $m(\varnothing)=1$, and let $X\subseteq S$ with $X$ and $S\setminus X$ both nonempty. If $m$ factorizes along $X$, i.e. $m(A)=m(A\cap X)\,m(A\setminus X)$ for all $A\subseteq S$, then
--
--   $$\mathrm{fcum}(m,S)=0.$$
--
--   For moment functionals this is Lemma A.3(1): a joint cumulant of two mutually independent nonempty groups of variables vanishes.
-- source:
--   Zhangsong Li, Almost Sharp Equivalence between AMP and Low-Degree Polynomials, STOC 2027 submission #180, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/180.pdf, Lemma A.3(1), p. 21

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLowDeg.RankOne

theorem fcum_indep {ι : Type*} [DecidableEq ι] (m : Finset ι → ℝ) (hm : m ∅ = 1)
    (S X : Finset ι) (hX : X ⊆ S) (hX1 : X.Nonempty) (hX2 : (S \ X).Nonempty)
    (hfac : ∀ A ⊆ S, m A = m (A ∩ X) * m (A \ X)) : fcum m S = 0 := by sorry

end AMPLowDeg.RankOne
