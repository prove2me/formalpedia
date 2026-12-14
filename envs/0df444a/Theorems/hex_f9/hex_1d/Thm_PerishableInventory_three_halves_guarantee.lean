-- Prove2me | Theorems.hex_f9.hex_1d.Thm_PerishableInventory_three_halves_guarantee
-- name    : PerishableInventory.three_halves_guarantee
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-11-25T02:16:26.127904+00:00
-- url     : https://prove2.me/theorems/f91d541e-c850-44c3-9fb7-0d9ac04eab98
-- title:
--   Corollary of Proposition 3: a $3/2$ guarantee when the expiry charge is moderate
-- statement:
--   Under the assumptions of Theorem 1 (i.i.d. nonnegative daily demand with finite mean, shelf life $m\ge1$, costs $h>0$, $p>0$, $w\ge0$), if
--   $$\frac{w}{mh}\le\frac{e}{3-e}\approx9.65,$$
--   then the best base-stock cost $C_1$ and the unrestricted optimum $C^*$ satisfy
--   $$C_1\le\frac32\,C^*.$$
--
--   This follows from Proposition 3 of an earlier version of the paper (the item `expiry_price_bound`), because the factor $e(mh+w)/(emh+(e-1)w)$ increases with $w/(mh)$ and equals $3/2$ when $w/(mh)=e/(3-e)$. Thus an extra cost above $50\%$ of the optimum requires the expiry charge to exceed about $9.65$ times the holding cost of a unit over its entire life.
--
--   **Formalization Note** The condition is written as $w\le\frac{e}{3-e}\,mh$, which is equivalent because $mh>0$. $C_1$ is `menuCost μ m h p w 1` and $C^*$ is `optCost μ m h p w`, both in $[0,\infty]$. The demand law $\mu$ is a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ (nonnegative demand) and finite mean, and the costs satisfy $h>0$, $p>0$, $w\ge0$; these are the standing assumptions of Section 3 of the paper.
--
--   In the current version of the paper, the $3/2$ guarantee holds whenever $w/(mh)\le1/(3x_\star-1)=18.2677\ldots$; see the item `three_halves_guarantee_root`. This item keeps the earlier condition $w/(mh)\le e/(3-e)$, which implies the current one.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 4.3, discussion after Proposition 3, p. 14, of which this is the earlier form with the condition w/(mh) <= e/(3-e).

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem three_halves_guarantee (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w)
    (hwm : w ≤ Real.exp 1 / (3 - Real.exp 1) * (m * h)) :
    menuCost μ m h p w 1 ≤ ENNReal.ofReal (3 / 2) * optCost μ m h p w := by sorry

end PerishableInventory
