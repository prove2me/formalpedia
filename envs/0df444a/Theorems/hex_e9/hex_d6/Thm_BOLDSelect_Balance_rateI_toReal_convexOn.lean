-- Prove2me | Theorems.hex_e9.hex_d6.Thm_BOLDSelect_Balance_rateI_toReal_convexOn
-- name    : BOLDSelect.Balance.rateI_toReal_convexOn
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:06:25.163175+00:00
-- url     : https://prove2.me/theorems/e9d650e4-8907-535c-8692-ad9662576c3d
-- title:
--   The rate function $u \mapsto I_x(u;\theta)$ is convex where it is finite
-- statement:
--   Let $F_x(\theta)$ be a probability law on $\mathbb R$ with log-moment generating function $\Psi(\gamma)=\log\mathbb E\,e^{\gamma W}\in(-\infty,+\infty]$, $W\sim F_x(\theta)$, and rate function
--
--   $$I_x(u;\theta)=\sup_{\gamma\in\mathbb R}\big(\gamma u-\Psi(\gamma)\big).$$
--
--   Let $S\subseteq\mathbb R$ be a convex set (an interval) on which $I_x(\cdot;\theta)$ is finite. Then $u\mapsto I_x(u;\theta)$ is convex on $S$: for $u_1,u_2\in S$ and $a,b\ge 0$ with $a+b=1$,
--
--   $$I_x(a u_1+b u_2;\theta)\le a\,I_x(u_1;\theta)+b\,I_x(u_2;\theta).$$
--
--   Convexity of the rate function in $u$ underlies the analysis of BOLD: it makes the derivative $D_x(u;\theta)=\partial I_x(u;\theta)/\partial u$ nondecreasing, so that the left side of equation (10) is monotone in $u$, and it gives the comparison $I_x(u;\theta)\le D_x(u;\theta)(u-\theta)$ used to bound the rescaled rates $\Gamma^n_{x,y}$ in (11).
--
--   **Formalization Note** The rate function `rateI` takes values in the extended reals; the statement is about its real part on a convex set where it is finite.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2 p. 3370 (I_x as the Fenchel-Legendre transform of Psi_x), §3 p. 3371 (D_x = dI_x/du, equations (9)-(10)) and §4 p. 3373 (I_x(u;theta) has its zero at u = theta)

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory
open scoped ENNReal

namespace BOLDSelect.Balance

/-- On any convex set `S` of points `u` where `I_x(u;θ)` is finite, the real-valued rate function
`u ↦ I_x(u;θ)` is convex (a supremum of affine functions of `u`). -/
theorem rateI_toReal_convexOn {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (θ : ℝ)
    (hP : IsProbabilityMeasure (Fam x θ)) (S : Set ℝ) (hS : Convex ℝ S)
    (hfin : ∀ u ∈ S, rateI Fam x u θ ≠ ⊤) :
    ConvexOn ℝ S (fun u => (rateI Fam x u θ).toReal) := by sorry

end BOLDSelect.Balance
