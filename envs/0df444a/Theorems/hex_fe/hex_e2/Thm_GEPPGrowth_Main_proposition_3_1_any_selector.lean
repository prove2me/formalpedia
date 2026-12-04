-- Prove2me | Theorems.hex_fe.hex_e2.Thm_GEPPGrowth_Main_proposition_3_1_any_selector
-- name    : GEPPGrowth.Main.proposition_3_1_any_selector
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-04T15:19:15.221831+00:00
-- url     : https://prove2.me/theorems/fee26b95-b369-5ef7-a125-e5b5e650be90
-- title:
--   Proposition 3.1 for an arbitrary measurable pivot selector — Conditional Gaussian residual columns
-- statement:
--   This is a variant of Proposition 3.1 of the paper in which the pivot rule is not assumed to be maximizing. It was noted by domodus, who proved the original statement, that the proof never uses maximality of the pivot.
--
--   Let $S$ be a positive semidefinite $(d+1)\times(d+1)$ matrix and let $p:\mathbb R^{d+1}\to\{1,\dots,d+1\}$ be **any** measurable selector of a coordinate (not necessarily $\arg\max_i |y[i]|$). Let the columns of $M^{(k)}$ be independent $N(0,S)$ vectors, let $y$ be the first column, $i=p(y)$, $r=y/y[i]$, and let $M^{(k+1)}$ be the residual matrix obtained by eliminating with pivot row $i$. Then the joint law of $(y, M^{(k+1)})$ is
--
--   $$
--   (y,\,M^{(k+1)})\ \sim\ \int N(0,S)(dy)\;\delta_y\otimes N\big(0,\Sigma^{(k+1)}(y)\big)^{\otimes d},\qquad \Sigma^{(k+1)}(y)=\Pi_1P_{1,i}(I-re_i^\top)S(I-e_ir^\top)P_{1,i}^\top\Pi_1^\top ,
--   $$
--
--   that is, conditionally on $y$ the columns of $M^{(k+1)}$ are independent $N(0,\Sigma^{(k+1)}(y))$ vectors.
--
--   The paper's Proposition 3.1 is the special case in which $p$ is a maximizing selector; that case is the distributional link between elimination with partial pivoting and the covariance transition.
--
--   Differences from the source:
--   - encoding: 1-based finite matrix and vector coordinates → zero-based Fin coordinates and explicitly translated dimensions; reason: a relabeling of every source instance; all arithmetic exponents remain real
--   - encoding: conditional independence of the remaining Gaussian columns → equality of joint measures with an explicitly integrated product Gaussian kernel; reason: equivalent disintegration statement, including singular positive semidefinite covariances
--   - encoding: the first-column maximizing pivot in a conditional-law assertion → an arbitrary measurable maximizing selector of that column; reason: makes the random-variable convention explicit and covers every such tie resolution, including singular covariance laws
--   - encoding: quotient r=y/y[i] where the pivot entry is nonzero → total real division with r=0 at y=0; reason: agrees on every defined source input; the zero-column event is null for every nonzero positive semidefinite covariance, and S=0 has deterministic zero columns
--   - strengthening: the hypothesis that the selector is maximizing is dropped; reason: the published proof of the original statement does not use it, and the paper's statement is the special case of a maximizing selector
-- source:
--   Daniel Spielman, Xifan Yu, STOC 2027 submission #1176 (October 2026), Proposition 3.1, printed p.7, PDF p.8 (variant without the max-pivot hypothesis)

import Definitions.hex_33.hex_eb.Def_GEPPGrowth_Main_Process
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix
noncomputable section

namespace GEPPGrowth.Main

/-- Proposition 3.1, printed p.7 / PDF p.8. Every measurable maximizing pivot selector, including all allowed tie choices; joint-law identity records conditional independence. Variant without the hypothesis that the selector is maximizing: the identity holds for every measurable selector. -/
theorem proposition_3_1_any_selector (d : ℕ) (S : Mat (d+1)) (hS : S.PosSemidef)
    (p : Vec (d+1) → Fin (d+1)) (hp : Measurable p) :
    (columnsLaw S (d+1)).map
      (fun M => ((fun i => M i 0), residualStepWith p M)) =
    (normal S).bind (fun y => (columnsLaw (updateAt S y (p y)) d).map (fun M => (y,M))) := by sorry

end GEPPGrowth.Main
