-- Prove2me | Theorems.hex_f1.hex_92.Thm_BOLDSelect_Balance_rateD_abs_le_of_mem_uIcc
-- name    : BOLDSelect.Balance.rateD_abs_le_of_mem_uIcc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:53:40.994068+00:00
-- url     : https://prove2.me/theorems/f192c6a2-7aaf-5574-b8ad-62fa7eeb10dd
-- title:
--   $|D_z(u;p)|$ grows as $u$ moves away from the mean
-- statement:
--   Let $F_z(p)$ be a probability law on $\mathbb R$ with finite mean $p$, with Cramér rate function $I_z(\cdot\,;p)$ and derivative $D_z(u;p)=\partial_u I_z(u;p)$. Let $w\in\mathbb R$, and suppose $(v,p)$ lies in the effective domain of $I_z$ for every $v$ between $w$ and $p$. Then for every $u$ between $w$ and $p$,
--
--   $$|D_z(u;p)|\le|D_z(w;p)|.$$
--
--   So on either side of the mean, the slope of the rate function grows in absolute value as one moves away from the mean. In the consistency proof (§4) this gives a uniform bound on $|D_z(u;p)|$ along a segment, for a rate function whose parameter $p$ is frozen.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2 p. 3371 (rate functions $I_x$ and their derivatives $D_x$); used in §4 p. 3374 (proof of Theorem 1)

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem rateD_abs_le_of_mem_uIcc {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (z : Fin M) (p w u : ℝ)
    (hP : IsProbabilityMeasure (Fam z p)) (hint : Integrable id (Fam z p))
    (hmean : ∫ t, t ∂(Fam z p) = p) (hdom : ∀ v ∈ uIcc w p, (v, p) ∈ effDom Fam z)
    (hu : u ∈ uIcc w p) : |rateD Fam z u p| ≤ |rateD Fam z w p| := by sorry

end BOLDSelect.Balance
