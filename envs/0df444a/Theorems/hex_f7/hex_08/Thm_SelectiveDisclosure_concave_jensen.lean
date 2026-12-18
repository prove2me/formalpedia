-- Prove2me | Theorems.hex_f7.hex_08.Thm_SelectiveDisclosure_concave_jensen
-- name    : SelectiveDisclosure.concave_jensen
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:40:25.143363+00:00
-- url     : https://prove2.me/theorems/f708e054-fa56-5cea-8583-71f6b275bdd3
-- title:
--   Jensen's inequality for an experiment (bounded concave value)
-- statement:
--   Let $\Theta$ be a finite state set and let $G:\mathbb R^{\Theta}\to\mathbb R$ be concave on the probability simplex $\Delta(\Theta)$ and bounded there, $|G(\mu)|\le C$ for all $\mu\in\Delta(\Theta)$. Let $\mu\in\Delta(\Theta)$ be a belief and let $e:\Theta\to\Delta(\mathbb N)$ be an experiment with countably many outcomes. Write
--   $$P(s)=\sum_{\theta}\mu(\theta)\,e(s\mid\theta)$$
--   for the probability of the outcome $s$ and $\mu_s=\mu\,e(s\mid\cdot)/P(s)$ for the Bayesian posterior after $s$. Then
--
--   $$\sum_{s\in\mathbb N} P(s)\,G(\mu_s)\;\le\;G(\mu).$$
--
--   Running an experiment and then collecting a concave value of the posterior never beats collecting it at the prior. This is the one-step form of the adaptive Jensen inequality used to bound the payoff of a sender who can design experiments sequentially (Dai, Fudenberg and Pei, *Bayesian Persuasion with Selective Disclosure*): it applies to the commitment value $\operatorname{cav}\bar u$ and, more generally, to any concave value function such as the value of the recommendation programme with an outside option used for the maximal type in the existence construction of footnote 10.
--
--   **Formalization Note** The posterior is the platform's `postOf μ e s`; outcomes of probability $0$ contribute $0$. Concavity is only assumed on the simplex, and only finite concavity is used: the countable sum is handled by truncation together with the posterior of the remaining outcomes.
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, Appendix C (concavification argument, pp. 24-25); generalizes the Jensen step used for cav ū

import Mathlib
import Definitions.hex_b6.hex_82.Def_SelectiveDisclosure_cavU

namespace SelectiveDisclosure

theorem concave_jensen {Θ : Type*} [Fintype Θ] [DecidableEq Θ] (G : (Θ → ℝ) → ℝ)
    (hG : ConcaveOn ℝ (stdSimplex ℝ Θ) G) (C : ℝ) (hC : ∀ μ ∈ stdSimplex ℝ Θ, |G μ| ≤ C)
    (μ : Θ → ℝ) (hμ : μ ∈ stdSimplex ℝ Θ) (e : Experiment Θ) :
    ∑' s, (∑ θ, μ θ * (e θ s).toReal) * G (postOf μ e s) ≤ G μ := by sorry

end SelectiveDisclosure
