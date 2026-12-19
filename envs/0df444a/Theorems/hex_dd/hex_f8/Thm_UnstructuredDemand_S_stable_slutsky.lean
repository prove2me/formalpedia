-- Prove2me | Theorems.hex_dd.hex_f8.Thm_UnstructuredDemand_S_stable_slutsky
-- name    : UnstructuredDemand.S.stable_slutsky
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T15:37:01.435452+00:00
-- url     : https://prove2.me/theorems/ddf83bb2-b61a-5819-b97c-fc0dbd671008
-- title:
--   Slutsky's lemma for $\mathcal M$-stable convergence
-- statement:
--   Let $(\Omega,\mathcal F,\mu)$ be a probability space, $\mathcal M$ a $\sigma$-algebra on $\Omega$, and $X_n$, $Y_n$, $Z$ real random variables. If $X_n\to Z$ $\mathcal M$-stably and
--
--   $$
--   Y_n-X_n=o_p(1),
--   $$
--
--   then $Y_n\to Z$ $\mathcal M$-stably as well.
--
--   This is the form of Slutsky's theorem used repeatedly in the paper: an estimator is asymptotically equivalent to its linear term, so it inherits the stable limit of that term.
--
--   **Formalization Note** Stable convergence is `StableInDistribution_v2` (tested on continuity points of the cdf of $Z$ and on $\mathcal M$-events); $o_p(1)$ is `StochLittleO` with rate $1$, i.e. convergence in measure to $0$, which does not require measurability of $Y_n-X_n$.
-- source:
--   Slutsky's theorem for stable convergence; Used in place of Theorem 2 of Hahn, Kuersteiner and Mazzocco (2022) in the proof of Proposition 1 of Hong et al., From Unstructured Data to Demand Counterfactuals: Theory and Practice, arXiv:2601.05374v2, pp. 45-47 (PDF 46-48), where the limit of the market/micro linear term is identified as M-stable mixed Gaussian.

import Definitions.hex_f2.hex_c2.Def_UnstructuredDemand_Asymptotics_v2

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace UnstructuredDemand.S

theorem stable_slutsky {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : ℕ → Ω → ℝ) (Z : Ω → ℝ)
    (hXY : StochLittleO μ (fun n w => Y n w - X n w) (fun _ => 1))
    (ℳ : MeasurableSpace Ω) (h : StableInDistribution_v2 μ ℳ X Z) :
    StableInDistribution_v2 μ ℳ Y Z := by sorry

end UnstructuredDemand.S
