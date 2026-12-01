-- Prove2me | Theorems.hex_de.hex_9a.Thm_BOLDSelect_Balance_rateI_toReal_pos_of_ne
-- name    : BOLDSelect.Balance.rateI_toReal_pos_of_ne
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:46:58.64937+00:00
-- url     : https://prove2.me/theorems/de9ab36a-8a54-5b1f-b75c-a39418556567
-- title:
--   Rate functions are strictly positive off the mean on the parameter boxes
-- statement:
--   Work in the setting of §2–§4 of the paper: for each alternative $x$ there is an open interval of parameters $\Theta_x$ containing the box $H_x=[a_x,b_x]$ (the standing convention on the parameter space), Assumption 1 bounds the rate $I_x(u;\theta)$ and its derivative $D_x(u;\theta)=\partial_u I_x(u;\theta)$ away from zero when $\theta\in H_x$ and $|u-\theta|>\varepsilon$, and Assumption 3 states that, for every pair of alternatives $x,y$, there is $C>0$ with
--
--   $$|D_x(u;\theta)|\le C\,|D_y(\theta;u)|\qquad (u\neq\theta).$$
--
--   Let $z$ be an alternative, let $p\in\Theta_z$ with $F_z(p)$ a probability law, and let $v\ne p$ be a point of the interior $(a_{x'},b_{x'})$ of some box $H_{x'}$. Then
--
--   $$I_z(v;p)>0.$$
--
--   This matters because $p$ need not lie in any box $H_x$: in the consistency proof $p$ is the frozen sample mean of an alternative sampled only finitely often, so Assumption 1 does not apply to it directly. The statement shows that such a rate function still cannot vanish on the side of the true means.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4 pp. 3373-3374, Assumptions 1 and 3; used in the proof of Theorem 1 (p. 3374)

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

/-- Under Assumptions 1 and 3, the rate `I_z(v;p)` of any member `p ∈ Θ_z` is strictly positive at
every point `v ≠ p` of the interior of some box `[a_{x'}, b_{x'}]`. -/
theorem rateI_toReal_pos_of_ne {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA3 : Assumption3 Fam) (z x' : Fin M) (p v : ℝ)
    (hP : IsProbabilityMeasure (Fam z p)) (hp : p ∈ Θ z) (hv : v ∈ Ioo (a x') (b x'))
    (hne : v ≠ p) : 0 < (rateI Fam z v p).toReal := by sorry

end BOLDSelect.Balance
