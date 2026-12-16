-- Prove2me | Theorems.hex_fe.hex_54.Thm_PerishableInventory_newsvendor_cap
-- name    : PerishableInventory.newsvendor_cap
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:24.029581+00:00
-- url     : https://prove2.me/theorems/fe54bf77-54aa-56a3-aa63-da22fe1c57f4
-- title:
--   Section 3.2: the newsvendor cap, and a best base stock between zero and the newsvendor target
-- statement:
--   Let daily demands be i.i.d. with law $\mu$, nonnegative, with finite mean, let the shelf life be $m\ge1$ and the costs $h>0$, $p>0$, $w\ge0$, and let $z^*=\inf\{y\ge0:\mathbb P(D\le y)\ge p/(p+h)\}$ be the newsvendor target. Write $C(\pi)$ for the long-run average cost of a policy $\pi$, $C(s)$ for that of ordering up to $s$ every period, and $C_1$ for the best base-stock cost. Then:
--
--   1. For every admissible policy $\pi$, there is an admissible policy $\pi'$, on the same demands and information, whose available stock never exceeds $z^*$ and whose cost is no higher: $Y'_t\le z^*$ in every period and on every demand path, and $C(\pi')\le C(\pi)$.
--   2. Some base stock in $[0,z^*]$ is a best base stock: $C(s)=C_1$ for some $s\in[0,z^*]$.
--
--   This is the newsvendor cap of Section 3.2: capping requests at $z^*$ can only reduce expiry, stock above $z^*$ cannot lower holding and lost-sales cost, and, since the cost of a fixed target varies continuously with the target, a best fixed target exists in $[0,z^*]$. It justifies restricting attention to stock in $[0,z^*]$, as in Lemma 1, Lemma B.1 and inequality (B.2), and taking the best fixed target $s_*\le z^*$ in Section 4.5.
--
--   **Formalization Note** Demands are those of a demand environment `S`, numbered from $0$. A policy is a target process adapted to the filtration of `S` (`Policy S`), and its available stock in period $t$ is `stockAfterOrder`, $Y_t=\max\{I_t,y_t\}$, where $I_t$ is the stock on hand before ordering, under the FIFO dynamics of `perishable_inventory_dynamics`. As in Online Appendix A.3, $\pi'$ requests $\min\{Y_t,z^*\}$, where $Y_t$ is the available stock of $\pi$. $C(\pi)$ is `avgCost`, a value in $[0,\infty]$, and $C_1$ is `menuCost μ m h p w 1`, the infimum over all demand environments and all policies whose targets take a single value.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, arXiv:2612.23335 (https://arxiv.org/abs/2612.23335), Section 3.2 (The Newsvendor Cap and Clearing Cycles), first paragraph, p. 8; proof in Online Appendix A.3, first paragraph, pp. ec3-ec4.

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace PerishableInventory

theorem newsvendor_cap (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) :
    (∀ π : Policy S, ∃ π' : Policy S,
      (∀ t ω, stockAfterOrder m (fun k => S.D k ω) (fun k => π'.y k ω) t ≤ nvTarget μ h p) ∧
      avgCost S m h p w π'.y ≤ avgCost S m h p w π.y) ∧
    ∃ s ∈ Set.Icc 0 (nvTarget μ h p),
      avgCost S m h p w (fun _ _ => s) = menuCost μ m h p w 1 := by sorry

end PerishableInventory
