-- Prove2me | Theorems.hex_db.hex_94.Thm_PerishableInventory_one_level_ratio_guarantee
-- name    : PerishableInventory.one_level_ratio_guarantee
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-11-25T01:42:04.260077+00:00
-- url     : https://prove2.me/theorems/db9486d7-34a2-5f63-bc20-fa44eebd37a6
-- title:
--   Corollary of Theorem 1 (the $e/(e-1)\approx1.582$ ratio guarantee)
-- statement:
--   Under the assumptions of Theorem 1 (i.i.d. nonnegative daily demand with finite mean, shelf life $m\ge1$, costs $h>0$, $p>0$, $w\ge0$), the best base-stock cost $C_1$ and the unrestricted optimum $C^*$ satisfy
--
--   $$C_1\le\frac{e}{e-1}\,C^*\approx1.582\,C^*.$$
--
--   This is the ratio form of the guarantee in the paper's title, stated in the paper right after Theorem 1: ordering up to the best fixed level every period, using only the total stock on hand, costs at most $e/(e-1)$ times the lowest long-run average cost of any policy, including policies that track the age of every unit.
--
--   **Formalization Note** $C_1$ is `menuCost μ m h p w 1` and $C^*$ is `optCost μ m h p w`, both in $[0,\infty]$. The demand law $\mu$ is a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ (nonnegative demand) and finite mean, and the costs satisfy $h>0$, $p>0$, $w\ge0$; these are the standing assumptions of Section 3 of the paper.
--
--   In the current version of the paper, Theorem 1 gives the smaller factor $\gamma_\star=1.542211\ldots<1.543$; see the item `one_level_ratio_1543`. This item keeps the earlier factor $e/(e-1)$, which follows from the current one.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 4, Theorem 1 and the discussion after it, pp. 9-10, of which this is the weaker form with e/(e-1) in place of gamma_star; abstract of an earlier version.

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem one_level_ratio_guarantee (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) :
    menuCost μ m h p w 1 ≤ ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1)) * optCost μ m h p w := by sorry

end PerishableInventory
