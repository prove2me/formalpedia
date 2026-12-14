-- Prove2me | Theorems.hex_f0.hex_a4.Thm_PerishableInventory_newsvendor_target_optimal_continuous
-- name    : PerishableInventory.newsvendor_target_optimal_continuous
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:25.093806+00:00
-- url     : https://prove2.me/theorems/f0a41be3-d2b9-5ffd-a6d0-2f429e3705a2
-- title:
--   Section 4.4, after Theorem 3: with demand continuous at a positive newsvendor target, that target is optimal exactly when nothing expires under it
-- statement:
--   Let daily demands be i.i.d. with law $\mu$, nonnegative, with finite mean, let the shelf life be $m\ge1$ and the costs $h>0$, $p>0$, $w>0$, and let $z^*=\inf\{y\ge0:\mathbb P(D\le y)\ge p/(p+h)\}$ be the newsvendor target. Suppose $z^*>0$ and daily demand is continuous at $z^*$, that is, $\mathbb P(D=z^*)=0$. Let $b(z^*)$ be the long-run fraction of days on which some units expire when the store orders up to $z^*$ every period, $C(z^*)$ the long-run average cost of that policy, and $C^*$ the unrestricted optimum. Then:
--
--   1. $\mathbb P(D<z^*)=p/(p+h)$, so the net saving of the last unit, $p-(p+h)\,\mathbb P(D<z^*)$, is zero.
--   2. $C(z^*)=C^*$ if and only if $b(z^*)=0$.
--
--   This is the remark after Theorem 3 (Optimality of the Newsvendor Target): if daily demand is continuous at $z^*>0$, the net saving of the last unit is zero, so with $w>0$ the newsvendor target is optimal precisely when no inventory expires under it. It follows from Theorem 3, the item `newsvendor_target_optimal_iff`.
--
--   **Formalization Note** Continuity at $z^*$ is the hypothesis $\mu(\{z^*\})=0$; no other continuity is assumed. Demands are those of a demand environment `S`, numbered from $0$. $b(z^*)$ is `expiryFrequency S m (nvTarget μ h p)`, the $\limsup$ of $n^{-1}\sum_{t<n}\mathbb P(E_t>0)$ under the fixed target $z^*$, a value in $[0,\infty]$ that is at most one. $C(z^*)$ is `avgCost S m h p w (fun _ _ => nvTarget μ h p)` and $C^*$ is `optCost μ m h p w`, both in $[0,\infty]$.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper (manuscript of Dec 2026, not yet posted), Section 4.4, the paragraph after Theorem 3 (Optimality of the Newsvendor Target), third sentence.

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace PerishableInventory

theorem newsvendor_target_optimal_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 < w) (hz : 0 < nvTarget μ h p)
    (hcont : μ {nvTarget μ h p} = 0) (S : DemandEnv μ) :
    (μ (Set.Iio (nvTarget μ h p))).toReal = p / (p + h) ∧
      (avgCost S m h p w (fun _ _ => nvTarget μ h p) = optCost μ m h p w ↔
        expiryFrequency S m (nvTarget μ h p) = 0) := by sorry

end PerishableInventory
