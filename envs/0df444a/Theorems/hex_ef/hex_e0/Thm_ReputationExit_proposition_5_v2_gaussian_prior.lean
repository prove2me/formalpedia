-- Prove2me | Theorems.hex_ef.hex_e0.Thm_ReputationExit_proposition_5_v2_gaussian_prior
-- name    : ReputationExit.proposition_5_v2_gaussian_prior
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:11:41.182072+00:00
-- url     : https://prove2.me/theorems/efe0cf56-8372-53e0-b912-03a0a76185ac
-- title:
--   Proposition 5 (essentially unique cutoff play) for normal priors
-- statement:
--   This is Proposition 5 of Luo, *Reputation in the Shadow of Exit* (pp. 20-21; proof pp. 35-36), in the corrected form of the milestone `ReputationExit.proposition_5_v2`, for normal priors. The source: "Suppose $\varsigma<\tilde\varsigma$ for some $\tilde\varsigma>0$ sufficiently small. Then for all $c$, there exists functions $x^*,\theta^*$ such that (1) the strategy $s(x,c)=\mathbf 1\{x<x^*(c)\}$ is the (essentially) unique strategy surviving iterative deletion of strictly dominated strategies; (2) $\theta^*(c)$ is strictly decreasing in $c$, and $\int s(x,c)\,dF_{x\mid\theta}\ge\theta$ if and only if $\theta\le\theta^*(c)$."
--
--   **Statement.** Consider the regime-change game of Section 5 whose prior density of the regime strength $\theta$ is the normal density with mean $m$ and variance $v>0$. Fix costs $0<\underline c\le\bar c$. There is $\tilde\varsigma>0$ such that for every $\varsigma\in(0,\tilde\varsigma)$ at which Assumption 3 holds there are functions $x^*,\theta^*$ with:
--
--   1. for every $c\in[\underline c,\bar c]$, the cutoff strategy $\mathbf 1\{x<x^*(c)\}$ survives iterated deletion of strictly dominated strategies, and every surviving strategy equals it almost everywhere under the law of a signal;
--   2. $\theta^*$ is strictly decreasing on $[\underline c,\bar c]$;
--   3. for every $c\in[\underline c,\bar c]$ and every $\theta$: $\int\mathbf 1\{x<x^*(c)\}\,dF_{x\mid\theta}\ge\theta$ if and only if $\theta\le\theta^*(c)$.
--
--   Normal priors are the standard specification in global games of regime change (e.g. Angeletos, Hellwig and Pavan 2007, cited on p. 22). Theorem 2 lets the prior variance $\tau$ shrink, and the result applies at every fixed $\tau>0$.
--
--   **Formalization Note** The conclusion is copied verbatim from `ReputationExit.proposition_5_v2`; only the hypothesis on the prior is added.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5, Proposition 5, pp. 20-21; proof in Appendix A, pp. 35-36

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Mathlib.Probability.Distributions.Gaussian.Real
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set NNReal ProbabilityTheory

/-- Luo, arXiv:2404.18884v8, Proposition 5, pp. 20--21, corrected form `proposition_5_v2`, for a normal prior. -/
theorem proposition_5_v2_gaussian_prior (G : RegimeGame) (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0)
    (hp : G.p = gaussianPDFReal m v)
    (clo chi : ℝ) (hclo : 0 < clo) (hchi : clo ≤ chi) :
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      ∃ xstar θstar : ℝ → ℝ,
        (∀ c ∈ Set.Icc clo chi, G.SurvivesIDSDS ς c (RegimeGame.cutoff (xstar c)) ∧
          ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
            π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff (xstar c)).1) ∧
        StrictAntiOn θstar (Set.Icc clo chi) ∧
        ∀ c ∈ Set.Icc clo chi, ∀ θ : ℝ,
          θ ≤ G.attackMass ς (RegimeGame.cutoff (xstar c)).1 θ ↔ θ ≤ θstar c := by sorry

end ReputationExit
