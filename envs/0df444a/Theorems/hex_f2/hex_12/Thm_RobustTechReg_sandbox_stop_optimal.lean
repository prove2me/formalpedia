-- Prove2me | Theorems.hex_f2.hex_12.Thm_RobustTechReg_sandbox_stop_optimal
-- name    : RobustTechReg.sandbox_stop_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:27:21.213595+00:00
-- url     : https://prove2.me/theorems/f21290ec-459f-5119-9443-5e3a4cba10a5
-- title:
--   Under the sandbox, continuing past the agent's stopping level never helps the principal
-- statement:
--   Let $\bar\ell$ be a $\mathcal G$-stopping level and let $\varphi^*=\varphi^*(\bar\ell)$ be the adaptive sandbox it induces ($\varphi^*_s=0$ for $s\le\bar\ell$ and $\varphi^*_s=+\infty$ for $s>\bar\ell$). Fix an agent learning process $\mathcal F\in\mathbb F$ and an agent preference $U=g\circ V\in\mathcal U$ ($g$ strictly increasing and convex). Let $\ell^*=\ell^*(\varphi^*,\mathcal F,U)$ be the agent's largest optimal stopping level under the sandbox. Then for every $\mathcal F$-stopping level $\tau$ with $\ell^*\le\tau\le\bar\ell$ almost surely,
--
--   $$
--   \mathbb E\big[V(\mu_\tau,\tau)\big]\;\le\;\mathbb E\big[V(\mu_{\ell^*},\ell^*)\big],
--   $$
--
--   where $\mu_\ell=\mathbb E[\theta\mid\mathcal F_\ell]$ is the agent's belief.
--
--   In words: in the fictional problem in which the principal takes control of the stopping decision from the agent's stopping level onward, observes the agent's information, and is restricted to the sandbox limit, the principal's optimal choice is to stop immediately. This is the step in the proof of Lemma 8 that turns $\ell^*(\varphi,\mathcal F,U)\ge\ell^*(\varphi^*,\mathcal F,U)$ into the payoff comparison, and with $\tau=\bar\ell$ it is the payoff guarantee of the sandbox in Theorem 1.
--
--   **Formalization Note** `payVal M F.F M.v ℓ` is $\mathbb E[V(\mu_\ell,\ell)]$ with the agent's belief $\mu_\ell$.
-- source:
--   Koh and Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Appendix A.5, proof of Lemma 8, pp. 63-64 ("the solution to the fictional problem in which the principal is in control of the stopping level from time ℓ*,U onward ... is simply s = ℓ*,U")

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

theorem sandbox_stop_optimal {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsStopLevel S.G ℓbar) (F : Learning S)
    (u : StatePayoff) (hu : u ∈ AgentPrefs M.v) (ℓs : Ω → L.Lvl)
    (hℓs : IsLStar S F u (sandbox ℓbar) ℓs) (τ : Ω → L.Lvl) (hτ : IsStopLevel F.F τ)
    (hlo : ∀ᵐ ω ∂M.P, ℓs ω ≤ τ ω) (hhi : ∀ᵐ ω ∂M.P, τ ω ≤ ℓbar ω) :
    payVal M F.F M.v τ ≤ payVal M F.F M.v ℓs := by sorry

end RobustTechReg
