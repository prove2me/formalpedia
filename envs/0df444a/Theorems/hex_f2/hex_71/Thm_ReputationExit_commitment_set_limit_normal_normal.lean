-- Prove2me | Theorems.hex_f2.hex_71.Thm_ReputationExit_commitment_set_limit_normal_normal
-- name    : ReputationExit.commitment_set_limit_normal_normal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:02:17.193714+00:00
-- url     : https://prove2.me/theorems/f271d0dc-6bbd-5732-ad6c-3222132044ea
-- title:
--   Normal-normal game: $c^*(\varsigma)\neq\emptyset$ and $c^*(\varsigma)\to\hat c$, the unique maximizer of the limit value $W$
-- statement:
--   In the normal-normal game, this computes the limit of the regime's optimal commitment posture $c^*(\varsigma)$ from Section 5.2 of Luo, *Reputation in the Shadow of Exit* (pp. 21–22), as signals become precise.
--
--   **Setting.** The game is the normal-normal regime-change game of footnote 21. Fix $\bar c>0$ and a cost $\kappa$ that is continuous and strictly increasing on $[0,\bar c]$, with $\kappa(0)=0$, $\kappa(\bar c)>1$ and $\kappa'(0)=0$. The strength is $\theta\sim\mathcal N(\mu,v)$ with $\mu\in(0,1)$ and $v>0$. Signals are $x=\theta+\varsigma\varepsilon$ with $\varepsilon\sim\mathcal N(0,w)$ and $w>0$. Let $c^*(\varsigma)$ be the set of lower Stackelberg actions of the $\varsigma$-game on $[0,\bar c]$, and define
--
--   $$
--   W(c)=\frac{S(c)\,(1-\kappa(c))}{1-S(c)},\qquad S(c)=P\Big(\theta\ge\frac1{1+c}\Big).
--   $$
--
--   **Statement.** Suppose $\hat c\in[0,\bar c]$ is the unique maximizer of $W$ on $[0,\bar c]$. Then for every $\varepsilon>0$ there is $\varsigma_0>0$ such that for all $\varsigma\in(0,\varsigma_0)$:
--
--   $$
--   c^*(\varsigma)\neq\emptyset\qquad\text{and}\qquad|c-\hat c|<\varepsilon\ \text{ for all } c\in c^*(\varsigma).
--   $$
--
--   So $c^*(\varsigma)\to\hat c$ as $\varsigma\to0$, and the commitment posture of Theorem 2 is the explicit solution $\hat c$ of a one-dimensional problem in the primitives.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, pp. 21-22 (definition of c*(0) and continuity remark); footnotes 21-22

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Mathlib.Probability.Distributions.Gaussian.Real
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology ProbabilityTheory NNReal

/-- Luo, arXiv:2404.18884v8, Section 5.2, pp. 21--22, normal-normal game (footnote 21) with κ'(0) = 0: if the limit commitment value `W(c) = S(c)(1-κ(c))/(1-S(c))`, `S(c) = P(θ ≥ 1/(1+c))`, has a unique maximizer `ĉ` on `[0, c̄]`, then for small noise the lower Stackelberg set c*(ς) is nonempty and lies within any prescribed distance of ĉ. -/
theorem commitment_set_limit_normal_normal (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hκ' : HasDerivAt kappa 0 0)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (v w : ℝ≥0) (hv : v ≠ 0) (hw : w ≠ 0)
    (chat : ℝ) (hchat : chat ∈ Set.Icc 0 cmax)
    (hmax : ∀ c ∈ Set.Icc 0 cmax, c ≠ chat →
      (∫ θ in Set.Ici (1 / (1 + c)), gaussianPDFReal mu v θ) * (1 - kappa c) /
          (1 - ∫ θ in Set.Ici (1 / (1 + c)), gaussianPDFReal mu v θ) <
        (∫ θ in Set.Ici (1 / (1 + chat)), gaussianPDFReal mu v θ) * (1 - kappa chat) /
          (1 - ∫ θ in Set.Ici (1 / (1 + chat)), gaussianPDFReal mu v θ)) :
    let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu v, gaussianPDFReal 0 w⟩
    ∀ ε > 0, ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0,
      (G.commitmentSet ς).Nonempty ∧ ∀ c ∈ G.commitmentSet ς, |c - chat| < ε := by sorry

end ReputationExit
