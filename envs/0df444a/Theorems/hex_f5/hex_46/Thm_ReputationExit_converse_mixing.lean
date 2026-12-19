-- Prove2me | Theorems.hex_f5.hex_46.Thm_ReputationExit_converse_mixing
-- name    : ReputationExit.converse_mixing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:40:23.987664+00:00
-- url     : https://prove2.me/theorems/f5463fb6-0f7f-5799-bc7a-272cfb19eea7
-- title:
--   Mixing probability and indifferent reply in the converse of Theorem 1
-- statement:
--   These are the two ingredients of the mixing Markov equilibrium built in the converse of Theorem 1 (case 2: the incentive constraint fails at some $\beta \in (0,1)$ but holds strictly at $\beta = 1$).
--
--   1. **The mixing probability.** Let $p = \mu_0(\omega_R) \in (0,1]$ be the prior probability of the rational type and $\beta \in (0,1)$. If $p > 1 - \beta$, there is a unique $\sigma \in (0,1)$ with
--   $$p\,\sigma + (1 - p) = \beta ,$$
--   namely $\sigma = (\beta - (1-p))/p$. If the rational type plays $c^*$ with probability $\sigma$, the short-run players face the action lottery $\beta c^*$. The paper notes this "is well-defined so long as $\mu_0(\omega_R) > 1 - \beta$".
--   2. **An indifferent reply.** Let $g$ be continuous on a connected set $S$ of short-run replies, with $g(\alpha_+) \le 0$ and $g(\alpha_-) \ge 0$ for some $\alpha_\pm \in S$. Then $g(a) = 0$ for some $a \in S$.
--
--   Part 2 is applied to $S = N(\hat\beta c^*)$ and $g(\alpha) = f(\alpha,c^*)[v(\alpha,c^*) + V_*] - f(\alpha,0)[v(\alpha,0) + \bar V_0]$. It gives a reply at which the long-run player is indifferent between $c^*$ and $0$.
-- source:
--   Reputation in the Shadow of Exit (mission resource), Appendix, proof of Theorem 1 (Converse), pp. 32-33: "Since g is continuous and N(β̂c*) is connected, we get that there is some a ∈ N(β̂,c*) such that g(a) = 0" and "σL(ht) ∈ (0,1) chosen so that µ0(ωR)σ(ht)(c*) + (1−µ0(ωR)) = β ... well-defined so long as µ0(ωR) > 1−β"

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

set_option autoImplicit false

namespace ReputationExit

theorem converse_mixing :
    (∀ {p β : ℝ}, 0 < p → p ≤ 1 → 0 < β → β < 1 → 1 - β < p →
      ∃! σ : ℝ, σ ∈ Set.Ioo (0 : ℝ) 1 ∧ p * σ + (1 - p) = β) ∧
    (∀ {X : Type} [TopologicalSpace X] {S : Set X} {g : X → ℝ}, IsPreconnected S →
      ContinuousOn g S → ∀ αp ∈ S, ∀ αm ∈ S, g αp ≤ 0 → 0 ≤ g αm → ∃ a ∈ S, g a = 0) := by sorry
