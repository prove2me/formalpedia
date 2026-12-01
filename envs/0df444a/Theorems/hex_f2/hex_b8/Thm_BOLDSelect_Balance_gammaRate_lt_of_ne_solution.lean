-- Prove2me | Theorems.hex_f2.hex_b8.Thm_BOLDSelect_Balance_gammaRate_lt_of_ne_solution
-- name    : BOLDSelect.Balance.gammaRate_lt_of_ne_solution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T04:12:24.357308+00:00
-- url     : https://prove2.me/theorems/f2b821a1-4e2d-5ab3-a9c0-b307397f5562
-- title:
--   Uniqueness of the minimizer in (4)/(10) under strictly increasing $D$
-- statement:
--   This is the uniqueness half of the source's statement that the infimum in (4) "is achieved at a unique $u$": under strict monotonicity of the rate derivatives, a solution of (10) is the unique minimizer of the weighted rate on the segment.
--
--   Assume the standing parameter-space convention. Let $x,y$ be alternatives with plug-in means $\theta_x\in\Theta_x$, $\theta_y\in\Theta_y$ and sample sizes $N_x,N_y$, not both zero. Assume that for $z\in\{x,y\}$ and every $q$ the derivative $u\mapsto D_z(u;q)$ is strictly increasing on the effective domain. Let $u$ be a point between $\theta_x$ and $\theta_y$ that solves (10):
--
--   $$
--   N_xD_x(u;\theta_x)+N_yD_y(u;\theta_y)=0 .
--   $$
--
--   Then for every other point $v\ne u$ between $\theta_x$ and $\theta_y$,
--
--   $$
--   \Gamma_{x,y}<N_xI_x(v;\theta_x)+N_yI_y(v;\theta_y),
--   $$
--
--   where $\Gamma_{x,y}=N_xI_x(u_{x,y};\theta_x)+N_yI_y(u_{x,y};\theta_y)$ is the rescaled rate (11).
--
--   Combined with the companion result that every solution of (10) attains $\Gamma_{x,y}$, this shows the minimizer of $v\mapsto N_xI_x(v;\theta_x)+N_yI_y(v;\theta_y)$ over the segment is unique. In particular (10) has exactly one solution there, so the root $u^n_{x,y}$, and the ratios in the total balance test (12), are well defined. Replacing $N$ by the proportions $\alpha$ and $\theta$ by $\mu$ gives the uniqueness claim for (4) and (9).
--
--   **Formalization Note** $u_{x,y}$ is `root Fam N θ x y`; rates are taken in $[0,\infty]$ as in `gammaRate`. The strict monotonicity hypothesis is the same as the one used for the corrected main theorem.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, p. 3371 ('the infimum in (4) is achieved at a unique u', equation (9)); §3, equations (10)-(11).

import Mathlib
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem gammaRate_lt_of_ne_solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ) (Θ : Fin M → Set ℝ)
    (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b) (N : Fin M → ℕ) (θ : Fin M → ℝ)
    (x y : Fin M) (hx : θ x ∈ Θ x) (hy : θ y ∈ Θ y)
    (hSx : ∀ q u v, (u, q) ∈ effDom Fam x → (v, q) ∈ effDom Fam x → u < v →
      rateD Fam x u q < rateD Fam x v q)
    (hSy : ∀ q u v, (u, q) ∈ effDom Fam y → (v, q) ∈ effDom Fam y → u < v →
      rateD Fam y u q < rateD Fam y v q)
    (hN : 0 < N x ∨ 0 < N y)
    (u : ℝ) (hu : u ∈ uIcc (θ x) (θ y))
    (heq : (N x : ℝ) * rateD Fam x u (θ x) + (N y : ℝ) * rateD Fam y u (θ y) = 0)
    (v : ℝ) (hv : v ∈ uIcc (θ x) (θ y)) (hvu : v ≠ u) :
    gammaRate Fam N θ x y <
      (N x : ℝ≥0∞) * rateE Fam x v (θ x) + (N y : ℝ≥0∞) * rateE Fam y v (θ y) := by sorry

end BOLDSelect.Balance
