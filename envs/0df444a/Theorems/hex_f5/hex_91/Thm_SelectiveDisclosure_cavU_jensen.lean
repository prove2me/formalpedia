-- Prove2me | Theorems.hex_f5.hex_91.Thm_SelectiveDisclosure_cavU_jensen
-- name    : SelectiveDisclosure.cavU_jensen
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:12:33.97491+00:00
-- url     : https://prove2.me/theorems/f59111f5-f60b-5410-a828-7c0f44bee755
-- title:
--   Jensen's inequality for the commitment value under Bayesian updating
-- statement:
--   Let $E$ be an environment with finitely many states and finitely many (at least one) actions, let $\mu\in\Delta(\Theta)$ be a belief (not necessarily of full support), and let $e$ be an experiment with outcomes in $\mathbb N$. For an outcome $s$ write $P(s)=\sum_\theta\mu(\theta)e(s\mid\theta)$ for its probability and $\mu_s$ for the Bayes posterior. Then
--
--   $$
--   \sum_{s\in\mathbb N}P(s)\,\operatorname{cav}\bar u(\mu_s)\;\le\;\operatorname{cav}\bar u(\mu).
--   $$
--
--   This is Jensen's inequality for the concave function $\operatorname{cav}\bar u$ along one step of Bayesian updating. Running an experiment and then persuading optimally at each posterior cannot beat persuading optimally at once. Iterated along the sender's history, it bounds the value of any sequence of additional experiments. In the source's equilibrium constructions this bounds what a deviating sender can obtain when disclosures are evaluated with honest or skeptical beliefs.
--
--   **Formalization Note.** `cavU`, `postOf` and `IsSplitOf` are defined in `Definitions.Def_SelectiveDisclosure_cavU`. The posterior of an outcome of probability zero is the zero vector, and it carries zero weight.
-- source:
--   arXiv:2601.05914v1 (Bayesian Persuasion with Selective Disclosure), Section 3, eq. (1) (p. 8): V-bar as the concavification of u-bar, evaluated at interim beliefs

import Mathlib
import Definitions.hex_b6.hex_82.Def_SelectiveDisclosure_cavU

namespace SelectiveDisclosure

theorem cavU_jensen {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
    (E : Environment Θ A) (μ : Θ → ℝ) (hμ : μ ∈ stdSimplex ℝ Θ) (e : Experiment Θ) :
    ∑' s, (∑ θ, μ θ * (e θ s).toReal) * E.cavU (postOf μ e s) ≤ E.cavU μ := by sorry

end SelectiveDisclosure
