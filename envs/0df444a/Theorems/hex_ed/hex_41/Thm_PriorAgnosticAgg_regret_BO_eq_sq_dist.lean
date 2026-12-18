-- Prove2me | Theorems.hex_ed.hex_41.Thm_PriorAgnosticAgg_regret_BO_eq_sq_dist
-- name    : PriorAgnosticAgg.regret_BO_eq_sq_dist
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:04:29.191845+00:00
-- url     : https://prove2.me/theorems/ed41ef5b-6dc6-54d0-b332-f49eb7d13031
-- title:
--   Eq. (8) for all Blackwell-ordered structures: regret = squared distance to the informed forecast
-- statement:
--   This is Eq. (8) in the proof of Corollary 4.1, stated for the whole Blackwell-ordered class (the source's "without loss of generality, assume Expert 2 is more informed" is replaced by a case split).
--
--   Fix a state space $\Theta=\{\theta_1\le\theta_2\}\subset[0,1]$ and a Blackwell-ordered information structure $\pi$. That is, one expert's signal is sufficient for the state given both signals:
--   $$\Pr[\theta=\theta_2\mid s_1,s_2]=\Pr[\theta=\theta_2\mid s_2]\ \text{a.s.}\qquad\text{or}\qquad \Pr[\theta=\theta_2\mid s_1,s_2]=\Pr[\theta=\theta_2\mid s_1]\ \text{a.s.}$$
--   Let $x_i=\mathbb E[\theta\mid s_i]$ be the reports. Then for every Borel measurable aggregation function $f:[0,1]^2\to[0,1]$,
--   $$L(f\mid\Theta,\pi)=\mathbb E\big[(f(x_1,x_2)-x_2)^2\big]\qquad\text{or}\qquad L(f\mid\Theta,\pi)=\mathbb E\big[(f(x_1,x_2)-x_1)^2\big],$$
--   according to which expert is more informed.
--
--   Consequently, in Blackwell-ordered structures the regret depends only on the joint law of the forecasts and not on the state values. This is what lets the paper transfer the known-state analysis of Arieli et al. (2018) to the unknown-state setting.
--
--   **Formalization Note** The Blackwell-order hypothesis is the mission's `IsBlackwellOrdered`: almost-sure equality of conditional expectations of the indicator $1\{\theta=\theta_2\}$. Regret is `regret f I`.
-- source:
--   arXiv:2604.24517v2, proof of Corollary 4.1 (upper bound), Eq. (8), p. 18

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses

universe u
open MeasureTheory

namespace PriorAgnosticAgg
theorem regret_BO_eq_sq_dist (f : ℝ → ℝ → ℝ) (hf : IsAggFn f)
    (hfm : Measurable (Function.uncurry f)) (I : Instance.{u}) (hBO : I.IsBlackwellOrdered) :
    regret f I = ∫ p, (f (I.report₁ p) (I.report₂ p) - I.report₂ p) ^ 2 ∂I.law ∨
    regret f I = ∫ p, (f (I.report₁ p) (I.report₂ p) - I.report₁ p) ^ 2 ∂I.law := by sorry
end PriorAgnosticAgg
