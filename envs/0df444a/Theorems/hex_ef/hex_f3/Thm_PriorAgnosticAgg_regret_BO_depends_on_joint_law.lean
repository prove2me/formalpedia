-- Prove2me | Theorems.hex_ef.hex_f3.Thm_PriorAgnosticAgg_regret_BO_depends_on_joint_law
-- name    : PriorAgnosticAgg.regret_BO_depends_on_joint_law
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:53:10.123082+00:00
-- url     : https://prove2.me/theorems/eff36bcc-2e42-5a5c-84d0-3dbb0a74d00d
-- title:
--   Blackwell-ordered regret depends only on the joint law of the forecasts
-- statement:
--   This formalizes the key observation in the upper-bound proof of Corollary 4.1: "the optimization problem in Eq. (8) is independent of the specific values of the state space $\Theta=\{\theta_1,\theta_2\}$. The expectation depends solely on the joint distribution of the experts' forecasts $(x_1,x_2)$."
--
--   Let $(\Theta,\pi)$ and $(\Theta',\pi')$ be two instances, possibly with different state spaces, priors and signal spaces. Suppose that in each of them expert 2 is the more informed expert:
--   $$\Pr[\theta=\theta_2\mid s_1,s_2]=\Pr[\theta=\theta_2\mid s_2]\quad\text{a.s.}$$
--   Suppose also that the report pairs $(x_1,x_2)$ have the same joint distribution on $[0,1]^2$ under $\pi$ and under $\pi'$. Then for every Borel measurable aggregation function $f:[0,1]^2\to[0,1]$,
--   $$L(f\mid\Theta,\pi)=L(f\mid\Theta',\pi').$$
--
--   This is why the minimax problem over Blackwell-ordered structures with unknown states reduces to the known-state problem of Arieli et al. (2018): the regret is a functional of the joint forecast law alone.
--
--   **Formalization Note** The joint law of the reports is the pushforward `I.law.map (fun p => (I.report₁ p, I.report₂ p))` on $\mathbb R^2$. The proof goes through Eq. (8) written as an integral against this pushforward.
-- source:
--   arXiv:2604.24517v2, proof of Corollary 4.1 (upper bound), paragraph after Eq. (8), p. 18

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses

universe u
open MeasureTheory

namespace PriorAgnosticAgg
theorem regret_BO_depends_on_joint_law (f : ℝ → ℝ → ℝ) (hf : IsAggFn f)
    (hfm : Measurable (Function.uncurry f)) (I J : Instance.{u})
    (hI : condExp I.sigma₁₂ I.law I.highInd =ᵐ[I.law] condExp I.sigma₂ I.law I.highInd)
    (hJ : condExp J.sigma₁₂ J.law J.highInd =ᵐ[J.law] condExp J.sigma₂ J.law J.highInd)
    (hlaw : I.law.map (fun p => (I.report₁ p, I.report₂ p))
      = J.law.map (fun p => (J.report₁ p, J.report₂ p))) :
    regret f I = regret f J := by sorry
end PriorAgnosticAgg
