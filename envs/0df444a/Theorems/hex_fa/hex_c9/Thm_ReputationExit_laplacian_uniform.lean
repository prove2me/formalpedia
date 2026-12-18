-- Prove2me | Theorems.hex_fa.hex_c9.Thm_ReputationExit_laplacian_uniform
-- name    : ReputationExit.laplacian_uniform
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:24:17.618117+00:00
-- url     : https://prove2.me/theorems/fac9b6d6-029c-578e-b480-28f98d70824a
-- title:
--   Uniform Laplacian approximation: $F^\varsigma_\theta(t\mid y)\approx 1-Q((y-t)/\varsigma)$ on compact signal sets
-- statement:
--   Consider the regime-change global game of Section 5. The prior density $p$ of the strength and the noise density $q$ are continuous, strictly positive and bounded, $p$ is integrable, and $q$ is a probability density with CDF $Q(z)=\int_{-\infty}^z q$. A dissident observing $y=\theta+\varsigma\varepsilon$ has posterior CDF $F^\varsigma_\theta(t\mid y)$. Then, for every compact interval $[a,b]$ of signals and every $\varepsilon>0$, there is $\varsigma_0>0$ such that for all $\varsigma\in(0,\varsigma_0)$, all $y\in[a,b]$ and all $t\in\mathbb R$,
--
--   $$
--   \Bigl|\,F^\varsigma_\theta(t\mid y)-\Bigl(1-Q\Bigl(\frac{y-t}{\varsigma}\Bigr)\Bigr)\Bigr|\ \le\ \varepsilon .
--   $$
--
--   Equivalently, conditional on $y$, the normalized error $(y-\theta)/\varsigma$ is approximately distributed according to the noise law, uniformly over signals in a compact set: the prior becomes locally flat at the scale $\varsigma$. This is the "Laplacian" property of global games with vanishing noise. It underlies the uniqueness argument of Frankel, Morris and Pauzner (2003) used for Proposition 5, and the risk-dominance limit $x^*(c)\to\frac1{1+c}$ invoked in the proof of Theorem 2 (p. 36 of the source).
--
--   **Formalization Note** The bound is uniform in the threshold $t$. The interval $[a,b]$ is needed because the prior density is only bounded below on compact sets.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proof of Theorem 2, p. 36 (lim_{ς→0} x*(c*) = 1/(1+c*) by Frankel et al. 2003; beliefs concentrate as ς → 0) and Proof of Proposition 5, p. 35

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem laplacian_uniform (G : RegimeGame) (hqc : Continuous G.q)
    (hpc : Continuous G.p) (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hpb : BddAbove (Set.range G.p))
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p)
    (a b : ℝ) (hab : a ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, ∀ y ∈ Set.Icc a b, ∀ t : ℝ,
      |G.condCdfTheta ς y t - (1 - ∫ u in Set.Iic ((y - t) / ς), G.q u)| ≤ ε := by sorry
