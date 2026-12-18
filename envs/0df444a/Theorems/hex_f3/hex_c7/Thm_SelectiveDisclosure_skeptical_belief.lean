-- Prove2me | Theorems.hex_f3.hex_c7.Thm_SelectiveDisclosure_skeptical_belief
-- name    : SelectiveDisclosure.skeptical_belief
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:07:48.652594+00:00
-- url     : https://prove2.me/theorems/f3c7525d-00d0-5afa-a152-2e920fea3f31
-- title:
--   Existence of a most skeptical belief on a set of states
-- statement:
--   Let $(\Theta,A,\pi_0,u^s,u^r)$ be an environment with finitely many states and finitely many (at least one) actions. For a belief $\mu\in\Delta(\Theta)$ write $\bar u(\mu)=\max_{a\in A^*(\mu)}u^s(a)$ and $\underline u(\mu)=\min_{a\in A^*(\mu)}u^s(a)$ for the sender's best and worst payoffs when the receiver best-responds to $\mu$. Let $S\subseteq\Theta$ be nonempty.
--
--   Then there is a belief $\mu_S$ with $\operatorname{supp}\mu_S\subseteq S$ such that for every belief $\mu'$ with $\operatorname{supp}\mu'\subseteq S$,
--
--   $$
--   \underline u(\mu_S)\;\le\;\underline u(\mu')\qquad\text{and}\qquad \underline u(\mu_S)\;\le\;\bar u(\mu').
--   $$
--
--   This is the most skeptical off-path belief available after a disclosed history whose consistent states are $S$. When the receiver holds $\mu_S$ and breaks ties against the sender, the sender's payoff is below what any sender reaching that information set could guarantee with honest beliefs. In particular, it is below $\bar u(\hat\pi_{hs})$ for every full history $hs$ consistent with the disclosure, and below $\bar u(\delta_\theta)$ for every $\theta\in S$. This is the punishment used off the path in the source's equilibrium constructions (Theorem 1, footnote 10, Appendix C).
-- source:
--   arXiv:2601.05914v1 (Bayesian Persuasion with Selective Disclosure), footnote 10 (p. 10) and Appendix C (p. 24): skeptical off-path beliefs and the payoff u-underline

import Mathlib
import Definitions.hex_65.hex_bd.Def_SelectiveDisclosure_Environment

namespace SelectiveDisclosure

theorem skeptical_belief {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
    (E : Environment Θ A) (S : Set Θ) (hS : S.Nonempty) :
    ∃ μ ∈ stdSimplex ℝ Θ, (∀ θ, 0 < μ θ → θ ∈ S) ∧
      ∀ μ' ∈ stdSimplex ℝ Θ, (∀ θ, 0 < μ' θ → θ ∈ S) →
        E.uLow μ ≤ E.uLow μ' ∧ E.uLow μ ≤ E.uBar μ' := by sorry

end SelectiveDisclosure
