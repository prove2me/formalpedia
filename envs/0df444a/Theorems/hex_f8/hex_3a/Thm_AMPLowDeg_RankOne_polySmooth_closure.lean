-- Prove2me | Theorems.hex_f8.hex_3a.Thm_AMPLowDeg_RankOne_polySmooth_closure
-- name    : AMPLowDeg.RankOne.polySmooth_closure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:26:47.306392+00:00
-- url     : https://prove2.me/theorems/f83a1947-88ed-418d-9986-595b44acde9d
-- title:
--   Closure properties of smooth functions of polynomial growth
-- statement:
--   Call $f:\mathbb R\to\mathbb R$ *PolySmooth* if it is $C^\infty$ and every derivative satisfies $|f^{(j)}(x)|\le C_j(1+|x|)^{L_j}$. Constants and the identity are PolySmooth, and the class is closed under products, sums, differentiation and iterated differentiation.
--
--   This class contains all posterior moments and cumulants (Lemma A.6) and is the natural hypothesis class for Gaussian integration by parts (Lemma A.2).
-- source:
--   Zhangsong Li, Almost Sharp Equivalence between AMP and Low-Degree Polynomials, STOC 2027 submission #180, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/180.pdf, Lemma A.6, p. 23; Lemma A.2, p. 21

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLowDeg.RankOne

theorem polySmooth_closure :
    (∀ c : ℝ, PolySmooth (fun _ => c)) ∧ PolySmooth (fun x => x) ∧
    (∀ f g : ℝ → ℝ, PolySmooth f → PolySmooth g → PolySmooth (fun x => f x * g x)) ∧
    (∀ f g : ℝ → ℝ, PolySmooth f → PolySmooth g → PolySmooth (fun x => f x + g x)) ∧
    (∀ f : ℝ → ℝ, PolySmooth f → PolySmooth (deriv f)) ∧
    (∀ (f : ℝ → ℝ) (j : ℕ), PolySmooth f → PolySmooth (iteratedDeriv j f)) := by sorry

end AMPLowDeg.RankOne
