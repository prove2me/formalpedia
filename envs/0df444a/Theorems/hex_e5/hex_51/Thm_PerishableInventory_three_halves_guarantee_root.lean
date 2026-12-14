-- Prove2me | Theorems.hex_e5.hex_51.Thm_PerishableInventory_three_halves_guarantee_root
-- name    : PerishableInventory.three_halves_guarantee_root
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-13T00:43:47.875325+00:00
-- url     : https://prove2.me/theorems/e551eded-a16b-52d5-b1da-0bd3a4ced96a
-- title:
--   Corollary of Proposition 3: a $3/2$ guarantee when $w/(mh)\le1/(3x_\star-1)\approx18.27$
-- statement:
--   Under the assumptions of Theorem 1 (i.i.d. nonnegative daily demand with law $\mu$ and finite mean, shelf life $m\ge1$, costs $h>0$, $p>0$, $w\ge0$), if the expiry cost satisfies
--
--   $$\frac{w}{mh}\le\frac{1}{3x_\star-1}=18.2677\ldots,$$
--
--   then the best base-stock cost satisfies $C_1\le\frac32\,C^*$. This follows from the second bound of Proposition 3, whose factor $(mh+w)/(mh+(1-x_\star)w)$ is at most $3/2$ exactly under this condition. The condition of an earlier version of the paper, $w/(mh)\le e/(3-e)\approx9.65$, is the item `three_halves_guarantee`.
--
--   **Formalization Note** The root is passed as a real $x$ with $0<x<1$ and $e(1-x)x^{x/(1-x)}=1$, where the power is `Real.rpow`; the item `fixed_root_facts` shows that exactly one such $x$ exists and gives its digits. Since $3x_\star>1$, the condition is stated as $w(3x-1)\le mh$. The demand law $\mu$ is a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ (nonnegative demand) and finite mean, and the costs satisfy $h>0$, $p>0$, $w\ge0$; these are the standing assumptions of Section 3 of the paper.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 4.3, discussion after Proposition 3, p. 14.

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem three_halves_guarantee_root (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hψ : Real.exp 1 * (1 - x) * x ^ (x / (1 - x)) = 1) (hwm : w * (3 * x - 1) ≤ m * h) :
    menuCost μ m h p w 1 ≤ ENNReal.ofReal (3 / 2) * optCost μ m h p w := by sorry

end PerishableInventory
