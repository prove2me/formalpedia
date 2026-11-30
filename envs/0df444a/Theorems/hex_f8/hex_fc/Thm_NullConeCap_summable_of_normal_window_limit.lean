-- Prove2me | Theorems.hex_f8.hex_fc.Thm_NullConeCap_summable_of_normal_window_limit
-- name    : NullConeCap.summable_of_normal_window_limit
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T23:11:50.444198+00:00
-- url     : https://prove2.me/theorems/f8fc34d9-029d-561c-929b-b60f236b48ee
-- title:
--   A normal limit of finite cut probabilities forces summability
-- statement:
--   Let $I$ be a label set and let $w:I\to\mathbb R$ have nonnegative values. Along a nontrivial filter, suppose the finite cuts $F_\alpha$ eventually contain every fixed finite subset of $I$. For a finite window $S\subseteq I$, set
--   $$
--   p_\alpha(S)=\frac{\sum_{i\in F_\alpha\cap S}w(i)}{\sum_{i\in F_\alpha}w(i)},
--   $$
--   taking the ratio to be zero if its denominator vanishes. Suppose $p_\alpha(S)$ tends to $\ell(S)$ for every fixed $S$, and $\ell(S)$ tends to $1$ as $S$ increases under inclusion. Then $w$ is summable.
--
--   For the sewn preparations in Chandrasekaran’s Eq. (D.22), $w(i)=\|C_b e_i\|^2$. A normal limiting state on the conjugate cut gives the continuity condition on $\ell$.
-- source:
--   Robert Sherwood, On closed gluing and finite-dimensionality in null-cone quantum gravity, §3, Eq. (5), https://doi.org/10.5281/zenodo.24572346. Konstantin Diachenko, Test for a normal limit of sewn preparations, https://github.com/konard/physical-unified-theory/blob/a758d2e701f1af8a12e18b9021cba054b9b56fa1/docs/case-studies/issue-119/analysis.md#test-for-a-normal-limit-of-sewn-preparations. Venkatesa Chandrasekaran, arXiv:2611.34924v1, Eq. (D.22).

import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.MetricSpace.Basic

open Filter
open scoped Topology

theorem NullConeCap.summable_of_normal_window_limit {ι κ : Type*} [DecidableEq ι] {f : Filter κ} [f.NeBot]
    (cuts : κ → Finset ι) (exhausts : Tendsto cuts f atTop)
    (weight : ι → ℝ) (nonnegative : 0 ≤ weight) (limit : Finset ι → ℝ)
    (converges : ∀ window, Tendsto
      (fun a => (∑ i ∈ cuts a ∩ window, weight i) / (∑ i ∈ cuts a, weight i))
      f (𝓝 (limit window))) (normal : Tendsto limit atTop (𝓝 1)) :
    Summable weight := by sorry
