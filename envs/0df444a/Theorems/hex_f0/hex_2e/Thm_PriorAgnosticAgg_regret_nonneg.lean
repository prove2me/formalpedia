-- Prove2me | Theorems.hex_f0.hex_2e.Thm_PriorAgnosticAgg_regret_nonneg
-- name    : PriorAgnosticAgg.regret_nonneg
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:44:05.778046+00:00
-- url     : https://prove2.me/theorems/f02e733a-a8b8-58a5-bd91-cb09bb3b0376
-- title:
--   Regret against the omniscient aggregator is nonnegative
-- statement:
--   For every binary state space $\Theta=\{\theta_1\le\theta_2\}\subset[0,1]$, every information structure $\pi$ and every Borel measurable aggregation function $f:[0,1]^2\to[0,1]$, the regret against the omniscient aggregator is nonnegative:
--   $$L(f\mid\Theta,\pi)=\mathbb E\Big[\ell\big(f(x(s)),\omega\big)-\ell\big(f^{\mathrm{Bayes}}(x(s)),\omega\big)\Big]\ \ge\ 0 .$$
--
--   This expresses that the omniscient forecast $f^{\mathrm{Bayes}}=\Pr[\omega=1\mid s]$ is Bayes-optimal under squared loss (Section 2), so that regret is a meaningful benchmark gap and every worst-case regret $\mathrm{Reg}_\Pi[f]$ is at least $0$.
--
--   **Formalization Note** Regret is `regret f I` for an `Instance` `I` with arbitrary measurable signal spaces; aggregation functions map $[0,1]^2$ into $[0,1]$ (`IsAggFn`).
-- source:
--   arXiv:2604.24517v2, Section 2 (omniscient benchmark, pp. 6-7) and Lemma 2.1, p. 7

import Mathlib
import Definitions.hex_cd.hex_d0.Def_PriorAgnosticAgg_Instance

universe u
open MeasureTheory

namespace PriorAgnosticAgg
theorem regret_nonneg (f : ℝ → ℝ → ℝ) (hf : IsAggFn f) (hfm : Measurable (Function.uncurry f))
    (I : Instance.{u}) : 0 ≤ regret f I := by sorry
end PriorAgnosticAgg
