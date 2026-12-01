-- Prove2me | Theorems.hex_fb.hex_46.Thm_BOLDSelect_Balance_rateI_toReal_le_of_le_of_le_mean
-- name    : BOLDSelect.Balance.rateI_toReal_le_of_le_of_le_mean
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:46:58.764507+00:00
-- url     : https://prove2.me/theorems/fb46d1cf-fb36-57f6-8b85-cc4a13daa469
-- title:
--   The rate function is nonincreasing to the left of the mean
-- statement:
--   Let $F_z(p)$ be a probability law on $\mathbb R$ with finite mean $p$, and let $I_z(\cdot\,;p)$ be its Cramér rate function (the Legendre transform of the log-moment generating function). Suppose $u\le w\le p$ and that $(v,p)$ lies in the effective domain of $I_z$ (the interior of the region where the rate is finite) for every $v\in[u,p]$. Then
--
--   $$I_z(w;p)\le I_z(u;p).$$
--
--   That is, the rate function is nonincreasing to the left of the mean. It follows from convexity of $I_z(\cdot\,;p)$ together with $I_z(p;p)=0\le I_z(u;p)$. Monotonicity away from the mean is used in the consistency argument (§4) to compare the rate at a solution of (10) with the rate at a fixed point between the means.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2 p. 3371 (properties of the rate function $I_x(\cdot;\theta)$); used in §4 p. 3374 (proof of Theorem 1)

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

/-- `u ↦ I_z(u;p)` is nonincreasing on `(-∞, p]` (as long as it is finite there). -/
theorem rateI_toReal_le_of_le_of_le_mean {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (z : Fin M)
    (p u w : ℝ) (hP : IsProbabilityMeasure (Fam z p)) (hint : Integrable id (Fam z p))
    (hmean : ∫ t, t ∂(Fam z p) = p) (huw : u ≤ w) (hwp : w ≤ p)
    (hdom : ∀ v ∈ Icc u p, (v, p) ∈ effDom Fam z) :
    (rateI Fam z w p).toReal ≤ (rateI Fam z u p).toReal := by sorry

end BOLDSelect.Balance
