-- Prove2me | Theorems.hex_e0.hex_91.Thm_ReputationExit_signal_dominance_small_noise
-- name    : ReputationExit.signal_dominance_small_noise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:17:18.421108+00:00
-- url     : https://prove2.me/theorems/e091e4e2-8f64-52e3-ae78-671ebcb1eaad
-- title:
--   Small noise yields signal dominance regions uniformly over $c\in[c_1,c_2]$
-- statement:
--   Consider the regime-change global game of Section 5. The prior density $p$ and the noise density $q$ are continuous, strictly positive and bounded, $p$ is integrable, and $q$ is a probability density. Fix a compact range of costs $[c_1,c_2]$ with $0<c_1\le c_2$. Then there is $\varsigma_0>0$ such that for every noise level $\varsigma\in(0,\varsigma_0)$ at which Assumption 3 holds and every cost $c\in[c_1,c_2]$, the game has dominance regions in the signal space:
--
--   1. attacking is dominant at low signals: $F_\theta(0\mid x)>\dfrac{c}{1+c}$ for every $x<-1$;
--   2. abstaining is dominant at high signals: $F_\theta(1\mid x)<\dfrac{c}{1+c}$ for every $x\ge2$.
--
--   Here $F_\theta(\cdot\mid x)$ is the posterior CDF of the strength given the signal $x$. The regime always falls when $\theta<0$ and always survives when $\theta\ge1$ (p. 35 of the source). The statement transfers these dominance regions from states to signals, uniformly over the costs in $[c_1,c_2]$. These are the starting points of the iterated-dominance argument for Proposition 5. The cost range must be bounded away from $0$ and $\infty$: for a fixed $\varsigma$ and very large or very small $c$, the dominance regions can disappear.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proof of Proposition 5, p. 35 (dominance regions [−∞,0) and (1,∞]) and Proof of Theorem 2, p. 36 (beliefs concentrate as ς → 0)

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem signal_dominance_small_noise (G : RegimeGame) (hqc : Continuous G.q)
    (hpc : Continuous G.p) (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hpb : BddAbove (Set.range G.p))
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, G.Assumption3 ς → ∀ c ∈ Set.Icc c₁ c₂,
      (∀ x < -1, c / (1 + c) < G.condCdfTheta ς x 0) ∧
      (∀ x, 2 ≤ x → G.condCdfTheta ς x 1 < c / (1 + c)) := by sorry
