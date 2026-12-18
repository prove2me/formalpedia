-- Prove2me | Theorems.hex_ef.hex_1b.Thm_SelectiveDisclosure_bridging_belief
-- name    : SelectiveDisclosure.bridging_belief
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:20:34.527497+00:00
-- url     : https://prove2.me/theorems/ef1be6b6-8875-5994-b222-77c195830fc1
-- title:
--   Bridging belief: best-reply payoffs sweep intermediate values on a segment
-- statement:
--   Let $\Theta$ be the finite state set, $A$ the finite (nonempty) action set, and for a belief $\pi$ let $A^*(\pi)$ be the receiver's set of optimal actions, with
--   $$
--   \underline u(\pi)=\min_{a\in A^*(\pi)}u^s(a),\qquad \bar u(\pi)=\max_{a\in A^*(\pi)}u^s(a)
--   $$
--   the sender's payoff when the receiver breaks ties against, respectively in favour of, the sender. Let $\mu_1,\mu_2\in\mathbb R^\Theta$ and $v\in\mathbb R$ satisfy
--   $$
--   \underline u(\mu_1)\le v\le \bar u(\mu_2).
--   $$
--   Then some belief $\mu$ on the segment $[\mu_1,\mu_2]$ satisfies
--   $$
--   \underline u(\mu)\le v\le \bar u(\mu),
--   $$
--   so that a receiver at belief $\mu$ can mix over best replies and give the sender expected payoff exactly $v$.
--
--   This intermediate-value property of the best-reply correspondence is used to construct off-path beliefs that leave the sender exactly indifferent between concealing everything and concealing part of a history, in the equilibrium constructions behind footnote 10, Theorem 1 and Theorem 3. If $\mu_1,\mu_2$ are probability vectors supported in a set $S$, so is every point of the segment.
--
--   **Formalization Note** $\underline u$ and $\bar u$ are `E.uLow` and `E.uBar`; the segment is Mathlib's `segment ℝ μ₁ μ₂`.
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, footnote 10 (p. 10; u-bar and u-underline) and Appendix C (p. 24); auxiliary to the constructive existence proof

import Mathlib
import Definitions.hex_65.hex_bd.Def_SelectiveDisclosure_Environment

namespace SelectiveDisclosure

theorem bridging_belief {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
    (E : Environment Θ A) (μ₁ μ₂ : Θ → ℝ) (v : ℝ)
    (h₁ : E.uLow μ₁ ≤ v) (h₂ : v ≤ E.uBar μ₂) :
    ∃ μ ∈ segment ℝ μ₁ μ₂, E.uLow μ ≤ v ∧ v ≤ E.uBar μ := by sorry

end SelectiveDisclosure
