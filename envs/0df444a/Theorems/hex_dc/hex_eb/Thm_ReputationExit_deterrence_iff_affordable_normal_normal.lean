-- Prove2me | Theorems.hex_dc.hex_eb.Thm_ReputationExit_deterrence_iff_affordable_normal_normal
-- name    : ReputationExit.deterrence_iff_affordable_normal_normal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:46:33.788996+00:00
-- url     : https://prove2.me/theorems/dceb88da-592c-5329-b508-20ce849e8d2c
-- title:
--   Normal-normal game: every $c^*\in c^*(0)$ deters at the mean iff some affordable action does
-- statement:
--   This is the equivalence stated after Theorem 2 in Luo, *Reputation in the Shadow of Exit* (Section 5.2, p. 22): "the regime can only successfully deter rebellion if and only if they are, on average, able to deter rebellion at the risk-dominant level."
--
--   **Setting.** The game is the normal-normal regime-change game of footnote 21. Fix $\bar c>0$ and a cost $\kappa$ that is continuous and strictly increasing on $[0,\bar c]$, with $\kappa(0)=0$, $\kappa(\bar c)>1$ and $\kappa'(0)=0$. The strength is $\theta\sim\mathcal N(\mu,\tau)$ with $\mu\in(0,1)$. Signals are $x=\theta+\varsigma\varepsilon$ with $\varepsilon\sim\mathcal N(0,w)$ and $w>0$. Let $c^*(0)=\limsup_{\varsigma\to0}c^*(\varsigma)$ be the set of limit commitment actions (p. 21).
--
--   **Statement.** There is $\bar\tau>0$ such that for every prior variance $\tau\in(0,\bar\tau)$:
--
--   $$
--   \Big(\forall c^*\in c^*(0):\ \frac1{1+c^*}<\mu\Big)\iff\Big(\exists c_1\in[0,\bar c]:\ \frac1{1+c_1}<\mu\ \text{ and }\ \kappa(c_1)<1\Big).
--   $$
--
--   The left side says every limit commitment action is in the survival case (1) of Theorem 2. The right side says some action the regime can afford ($\kappa(c_1)<1$, i.e. a positive per-period payoff $1-\kappa(c_1)$) deters rebellion at the risk-dominant threshold on average.
--
--   When the right side fails, the left side fails at every variance. In that case $c^*(0)$ is nonempty and lies entirely in the regime-failure case (2).
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, p. 22 (discussion after Theorem 2); c*(0) defined on p. 21; footnotes 21-22

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Mathlib.Probability.Distributions.Gaussian.Real
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology ProbabilityTheory NNReal

/-- Luo, arXiv:2404.18884v8, Section 5.2, p. 22 ("the regime can only successfully deter rebellion if and only if they are, on average, able to deter rebellion at the risk-dominant level"), normal-normal game of footnote 21 with κ'(0) = 0: for every small prior variance τ, every `c* ∈ c*(0)` deters at the mean (`1/(1+c*) < μ`) if and only if some affordable action `c1 ∈ [0, c̄]` (`κ(c1) < 1`) does. -/
theorem deterrence_iff_affordable_normal_normal (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hκ' : HasDerivAt kappa 0 0)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (w : ℝ≥0) (hw : w ≠ 0) :
    ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
      let G : RegimeGame :=
        ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
      ((∀ c ∈ G.cstarZero, 1 / (1 + c) < mu) ↔
        ∃ c1 ∈ Set.Icc 0 cmax, 1 / (1 + c1) < mu ∧ kappa c1 < 1) := by sorry

end ReputationExit
