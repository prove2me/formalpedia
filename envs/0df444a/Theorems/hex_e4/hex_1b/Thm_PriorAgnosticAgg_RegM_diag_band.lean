-- Prove2me | Theorems.hex_e4.hex_1b.Thm_PriorAgnosticAgg_RegM_diag_band
-- name    : PriorAgnosticAgg.RegM_diag_band
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:43:53.05113+00:00
-- url     : https://prove2.me/theorems/e41b2a1f-b270-5d29-a9f5-a38b60bda05c
-- title:
--   Marginal-aware minimax aggregators satisfy $|g(\delta_x,\delta_x)(x,x)-x|\le|x-\tfrac12|$
-- statement:
--   **Knowing the marginals does not help on the diagonal.** In the setting of Section 5 an aggregator $g$ may depend on the two experts' marginal forecast distributions $P_1,P_2$; write $g(P_1,P_2)(x_1,x_2)$ for the aggregation function it selects. Let $R_{M}(g)$ be its worst-case regret over all binary-state information structures (general structures, unknown state space), whose minimax value is $\tfrac14$ (Proposition 5.4).
--
--   For every marginal-aware aggregator $g$ and every $x\in(0,1)$:
--
--   1. $$\bigl(g(\delta_x,\delta_x)(x,x)-x\bigr)^2+x(1-x)\le R_M(g),$$ where $\delta_x$ is the point mass at $x$.
--   2. If $R_M(g)\le\tfrac14$, then $$\min\bigl(\tfrac12,\,2x-\tfrac12\bigr)\le g(\delta_x,\delta_x)(x,x)\le\max\bigl(\tfrac12,\,2x-\tfrac12\bigr),$$ that is, $|g(\delta_x,\delta_x)(x,x)-x|\le|x-\tfrac12|$.
--
--   The witness is the XOR structure with prior $x$: each expert's signal alone is uninformative, so both experts report $x$ with probability one and both marginal distributions are $\delta_x$, while the two signals together reveal the state. Marginal information therefore cannot distinguish this structure from the trivial one, and the diagonal constraint that holds for prior-free minimax aggregators carries over verbatim to marginal-aware ones.
--
--   **Formalization Note** A marginal-aware aggregator is a map `Measure ℝ → Measure ℝ → ℝ → ℝ → ℝ`; `RegM g (fun _ => True)` is its `EReal`-valued worst-case regret over all instances.
-- source:
--   arXiv:2604.24517v2, Section 5 (marginal-aware aggregators) and Proposition 5.4 (p. 24): minimax value 1/4 on general structures

import Mathlib
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg
universe u

namespace PriorAgnosticAgg
open MeasureTheory
theorem RegM_diag_band (g : MarginalAgg) (h : RegM.{u} g (fun _ => True) ≤ ((1 / 4 : ℝ) : EReal))
    (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    (((g (Measure.dirac x) (Measure.dirac x) x x - x) ^ 2 + x * (1 - x) : ℝ) : EReal) ≤
        RegM.{u} g (fun _ => True) ∧
      min (1 / 2) (2 * x - 1 / 2) ≤ g (Measure.dirac x) (Measure.dirac x) x x ∧
      g (Measure.dirac x) (Measure.dirac x) x x ≤ max (1 / 2) (2 * x - 1 / 2) := by sorry
end PriorAgnosticAgg
