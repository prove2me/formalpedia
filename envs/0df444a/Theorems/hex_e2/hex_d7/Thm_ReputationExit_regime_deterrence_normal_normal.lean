-- Prove2me | Theorems.hex_e2.hex_d7.Thm_ReputationExit_regime_deterrence_normal_normal
-- name    : ReputationExit.regime_deterrence_normal_normal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:16:05.518365+00:00
-- url     : https://prove2.me/theorems/e2d7ff52-ed66-5c6a-b906-719afd6292e8
-- title:
--   Normal-normal regime game: for small variance, $c^*(0)\neq\emptyset$ and every $c^*\in c^*(0)$ deters at the mean
-- statement:
--   This identifies which case of Theorem 2 of Luo, *Reputation in the Shadow of Exit* (p. 22) applies in the normal-normal game, and shows that its hypotheses can be met. Theorem 2 is stated for a commitment action $c^*\in c^*(0)$, with $c^*\neq0$, and has two cases according to the sign of $\mu-\frac1{1+c^*}$.
--
--   **Setting.** Fix the action bound $\bar c>0$ and a cost $\kappa$: continuous and strictly increasing on $[0,\bar c]$, $\kappa(0)=0$, $\kappa(\bar c)>1$, and $\kappa'(0)=0$. Let $\mu\in(0,1)$ and $w>0$. For $\tau>0$, the regime strength is $\theta\sim\mathcal N(\mu,\tau)$ and a dissident's signal is $x=\theta+\varsigma\varepsilon$ with $\varepsilon\sim\mathcal N(0,w)$. Write $c^*_\tau(0)$ for the set of limit commitment actions of this game.
--
--   **Statement.** Suppose some cost $c_1\in[0,\bar c]$ is affordable and deters at the mean:
--   $$\kappa(c_1)<1,\qquad\frac1{1+c_1}<\mu.$$
--   Then there is $\bar\tau>0$ such that for every $\tau\in(0,\bar\tau)$:
--
--   1. $c^*_\tau(0)\neq\emptyset$;
--   2. every $c^*\in c^*_\tau(0)$ satisfies $c^*>0$ and $\frac1{1+c^*}<\mu$.
--
--   Explicitly, $\bar\tau=(\mu-\frac1{1+c_1})^2\frac{1-\kappa(c_1)}{2-\kappa(c_1)}$ works. So for concentrated priors the regime's limit commitment action exists, is nonzero, and lies in case (1) of Theorem 2, where the regime deters rebellion and secures its Stackelberg payoff in every Markov equilibrium.
--
--   **Formalization Note** `G.cstarZero` is the platform's limsup set $c^*(0)$ for the game with prior `gaussianPDFReal mu τ.toNNReal` and noise `gaussianPDFReal 0 w`.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, pp. 21-22 (definition of c*(0), Theorem 2 and footnote 22); footnote 21, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Mathlib.Probability.Distributions.Gaussian.Real
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology ProbabilityTheory NNReal

/-- Luo, arXiv:2404.18884v8, Section 5.2, pp. 21--22, normal-normal game: when some affordable cost deters at the mean and κ'(0) = 0, for every small prior variance τ the set c*(0) is nonempty and each of its elements c* is positive with 1/(1+c*) < μ (case (1) of Theorem 2). -/
theorem regime_deterrence_normal_normal (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hκ' : HasDerivAt kappa 0 0)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (w : ℝ≥0) (hw : w ≠ 0)
    (c1 : ℝ) (hc1 : c1 ∈ Set.Icc 0 cmax) (hc1μ : 1 / (1 + c1) < mu) (hκ1 : kappa c1 < 1) :
    ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
      let G : RegimeGame :=
        ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
      G.cstarZero.Nonempty ∧ ∀ c ∈ G.cstarZero, 1 / (1 + c) < mu ∧ 0 < c := by sorry

end ReputationExit
