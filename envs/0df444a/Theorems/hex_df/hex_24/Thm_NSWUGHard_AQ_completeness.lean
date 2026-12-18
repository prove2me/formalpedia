-- Prove2me | Theorems.hex_df.hex_24.Thm_NSWUGHard_AQ_completeness
-- name    : NSWUGHard.AQ.completeness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:18:35.360545+00:00
-- url     : https://prove2.me/theorems/df240e70-5a88-55e9-ae15-cf6492f8f8f1
-- title:
--   Completeness of the general dictator test (Theorem A.1)
-- statement:
--   Let $q+1$ be prime, $0<\varepsilon<1$, $R\ge1$, and consider Problem Instance Family 3. Let $X$ be an allocation whose large-good recipients are exactly the agents $x\in\{0,\dots,q\}^R$ with $x_i>0$, for some coordinate $i$ (that is, $f_X(x)=\mathbf 1\{x_i>0\}$). Then there is an allocation $X'$ with $f_{X'}=f_X$ in which every agent $u$ receiving no large good in $X$ has
--
--   $$v_u(X'_u)\ge\frac{1-\varepsilon}{(q+1)^{R-1}}.$$
--
--   This is the completeness half of Theorem A.1 (the hypothesis that $q(q+1)^{R-1}$ agents receive a large good is implied by the form of $f_X$ and is not needed).
-- source:
--   arXiv:2605.27098v2 (Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture), Appendix A, Theorem A.1 (Completeness), p. 26

import Mathlib
import Definitions.hex_10.hex_5b.Def_NSWUGHard_Family3

noncomputable section
open Classical

namespace NSWUGHard.AQ

/-- Completeness of the general dictator test (Theorem A.1): if the large-good recipients are the
agents with `x_i > 0`, the remaining agents can all get utility `≥ (1 − ε)/(q+1)^{R−1}`. -/
theorem completeness (q : ℕ) (hprime : (q + 1).Prime) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (R : ℕ) (hR : 0 < R) (X : Allocation (AgentQ q R) (GoodQ q R)) (i : Fin R)
    (hX : ∀ x, fXQ X x = if 0 < x i then 1 else 0) :
    ∃ X' : Allocation (AgentQ q R) (GoodQ q R), fXQ X' = fXQ X ∧
      ∀ u, u ∉ largeRecipientsQ X →
        (1 - ε) / ((q : ℝ) + 1) ^ (R - 1) ≤ bundleValue (famQVal q R ε) X' u := by sorry

end NSWUGHard.AQ
