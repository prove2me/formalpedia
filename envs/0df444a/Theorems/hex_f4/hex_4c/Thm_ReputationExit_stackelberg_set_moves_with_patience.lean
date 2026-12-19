-- Prove2me | Theorems.hex_f4.hex_4c.Thm_ReputationExit_stackelberg_set_moves_with_patience
-- name    : ReputationExit.stackelberg_set_moves_with_patience
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:58:35.408417+00:00
-- url     : https://prove2.me/theorems/f44c03f0-e521-551e-8be2-11dec25ed74b
-- title:
--   An environment where $c^*(\delta)=\{1/(1+\sqrt{1-\delta})\}$, so no finite $\Omega$ meets $c^*(\delta)$ for all $\delta$ near $1$
-- statement:
--   The Stackelberg action can move with the discount factor, so no finite set of commitment types keeps up with it (Luo, *Reputation in the Shadow of Exit*, Supplemental Appendix B.3, p. 41).
--
--   **Context.** In the discounted game, the set $c^*(\delta)$ of lower Stackelberg actions depends on $\delta$; Proposition B.1 shows it is increasing. Appendix B.3 observes that it is therefore "not clear that there is a finite set $\Omega$ such that $\Omega\cap c^*$ is nonempty for all $\delta$ close to 1". This is why Theorem 3 indexes the commitment type by the discount factor, $\Omega(\delta)=\{\omega_R,\omega_{c^*(\delta)}\}$. This result shows that the difficulty is real.
--
--   **Statement.** There is a reduced-form environment with action set $C=[0,1]$ and the following properties.
--
--   1. **Standing assumptions.** Every short-run reply $r$ yields a survival probability $f=r\in(0,1]$ that does not depend on the long-run action. The stage payoff is $f\cdot v$ with $v(c)=1-c$. So for every reply and every $m\ge0$, the action $c=0$ is the unique maximizer of $f(r,c)\,[v(c)+m]$; this is the Assumption 1 property. Every pure action has a short-run reply.
--   2. **Moving Stackelberg action.** For every $\delta\in[0,1)$,
--   $$
--   c^*(\delta)=\Big\{\frac{1}{1+\sqrt{1-\delta}}\Big\}.
--   $$
--   3. The map $\delta\mapsto\frac{1}{1+\sqrt{1-\delta}}$ is strictly increasing on $[0,1]$.
--   4. **No finite set of types suffices.** For every finite set $\Omega\subset\mathbb R$, there is $\bar\delta<1$ such that $\Omega\cap c^*(\delta)=\varnothing$ for all $\delta\in(\bar\delta,1)$.
--
--   In the example, the reply to the commitment $c>0$ yields survival probability $c$, and the reply to $c=0$ yields $\frac1{10}$. The lower Stackelberg value is then
--
--   $$
--   V_*(\delta,c)=\frac{c(1-c)}{1-\delta c}\qquad(c>0).
--   $$
--
--   It trades off the stage payoff $1-c$ against the survival gain $c$, and a more patient player puts more weight on survival.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Supplemental Appendix B.3, p. 41 (first paragraph: order-of-limits problem, no finite Ω with Ω ∩ c* nonempty for all δ close to 1); Section B.2, p. 39 (definition of c*(δ))

import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted
set_option autoImplicit false

namespace ReputationExit

open Filter Topology

/-- Luo, arXiv:2404.18884v8, Supplemental Appendix B.3, p. 41 ("since the long-run player's Stackelberg action depends on the discount rate, it is not clear that there is a finite set Ω such that Ω ∩ c* is nonempty for all δ close to 1"): there is an environment on C = [0,1] (positive survival independent of the long-run action, stage payoff strictly maximized at 0) whose lower Stackelberg set at discount δ is the single point 1/(1+√(1-δ)), strictly increasing in δ, so every finite set Ω misses c*(δ) for all δ close to 1. -/
theorem stackelberg_set_moves_with_patience :
    ∃ E : Env ℝ Unit, E.C = Set.Icc 0 1 ∧
      (∀ γ : PMF E.C, ∀ r ∈ E.resp γ, 0 < r ∧ r ≤ 1 ∧ (∀ c : E.C, E.surv r c = r) ∧
        ∀ m : ℝ, 0 ≤ m → ∀ d : E.C, d ≠ E.zero →
          E.pay r d + m * E.surv r d < E.pay r E.zero + m * E.surv r E.zero) ∧
      (∀ c : E.C, (E.resp (PMF.pure c)).Nonempty) ∧
      (∀ δ ∈ Set.Ico (0 : ℝ) 1, E.stackelbergSet δ = {1 / (1 + Real.sqrt (1 - δ))}) ∧
      StrictMonoOn (fun δ : ℝ => 1 / (1 + Real.sqrt (1 - δ))) (Set.Icc 0 1) ∧
      ∀ Ω : Set ℝ, Ω.Finite → ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∀ c ∈ Ω, c ∉ E.stackelbergSet δ := by sorry

end ReputationExit
