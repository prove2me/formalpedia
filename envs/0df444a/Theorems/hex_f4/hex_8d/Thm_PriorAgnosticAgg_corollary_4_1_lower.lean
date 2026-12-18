-- Prove2me | Theorems.hex_f4.hex_8d.Thm_PriorAgnosticAgg_corollary_4_1_lower
-- name    : PriorAgnosticAgg.corollary_4_1_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:44:04.129621+00:00
-- url     : https://prove2.me/theorems/f48da638-099a-54ee-8a1f-fb3bcd1b05ca
-- title:
--   Blackwell-ordered lower bound $(5\sqrt5-11)/8$
-- statement:
--   Let $\Pi_{BO}$ be the class of Blackwell-ordered information structures: a state space $\Theta=\{\theta_1,\theta_2\}\subseteq[0,1]$, a prior, and signals $s_1,s_2$ such that one of the two experts (either one) is Blackwell more informative, i.e. his signal is a sufficient statistic for $(s_1,s_2)$ with respect to the state. Then every aggregation function $f:[0,1]^2\to[0,1]$ has worst-case regret at least
--   $$\mathrm{Reg}_{\Pi_{BO}}[f]\;\ge\;\frac{5\sqrt5-11}{8}\approx 0.0225,$$
--   that is, $\inf_f \mathrm{Reg}_{\Pi_{BO}}[f]\ge (5\sqrt5-11)/8$.
--
--   This is the lower-bound half of Corollary 4.1. It shows that, for Blackwell-ordered structures, not knowing the state values cannot help the aggregator beat the known-state minimax value of Arieli et al. (2018); together with the matching upper bound for the precision scheme it pins down the minimax regret.
--
--   **Formalization Note** No measurability of $f$ is assumed: the bound is witnessed by finite information structures, on which every function is measurable.
-- source:
--   Chen, Peng, Tang, Prior-Agnostic Robust Forecast Aggregation, arXiv:2604.24517v2, Corollary 4.1 (p. 17), lower bound; construction from Arieli, Babichenko, Smorodinsky 2018, Robust Forecast Aggregation (PNAS; arXiv:1710.02838), proof of Theorem 1 (lower bound)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses

universe u
namespace PriorAgnosticAgg

/-- Lower bound of Corollary 4.1 (arXiv:2604.24517v2, p. 17; construction of Arieli, Babichenko and
Smorodinsky 2018, proof of Theorem 1): over Blackwell-ordered information structures (unknown state space,
either expert may be the better informed), no aggregation function has worst-case regret below
`(5√5 − 11)/8`. -/
theorem corollary_4_1_lower :
    (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal) ≤ ⨅ f : {f : ℝ → ℝ → ℝ // IsAggFn f}, RegBO.{u} f.1 := by sorry

end PriorAgnosticAgg
