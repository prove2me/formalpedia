-- Prove2me | Theorems.hex_ec.hex_5d.Thm_UnstructuredDemand_case1_variance_lower_bound
-- name    : UnstructuredDemand.case1_variance_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:04:58.476798+00:00
-- url     : https://prove2.me/theorems/ec5d171a-492b-5574-95a2-1ed5a9172711
-- title:
--   Prop. 2: weights (31) minimize the class variance
-- statement:
--   **The optimal weights minimize the asymptotic variance (Proposition 2, minimization part).** In the combined market-level/microdata model of Case 1, consider the class of bias-corrected estimators with weights $c\in\mathbb R^{\dim z}$ and $d_1,\dots,d_\tau\in\mathbb R^{\dim m}$ that are measurable with respect to the conditioning $\sigma$-field $\mathcal M$ and satisfy the orthogonality condition (29):
--
--   $$
--   \mathbb E[\dot k_t(\gamma_0)]-G'c-\sum_{t=1}^{\tau}M_t'd_t=0 .
--   $$
--
--   The asymptotic variance of such an estimator is
--
--   $$
--   \operatorname{Var}(k_t(\gamma_0))+c'Vc-2c'K+\sum_{t=1}^{\tau}r_t\,d_t'V_td_t .
--   $$
--
--   Under Assumption 1 of the paper, almost surely this variance is at least the minimal variance (27),
--
--   $$
--   V_{bc}=\operatorname{Var}(k_t(\gamma_0))+h'H^{-1}h-K'V^{-1}K,
--   $$
--
--   where $H=G'V^{-1}G+\sum_tM_t'(r_tV_t)^{-1}M_t$ and $h=\mathbb E[\dot k_t(\gamma_0)]-G'V^{-1}K$.
--
--   Here $V$ and $K$ are the covariance of the aggregate moments and their covariance with $k_t(\gamma_0)$, $G$ is the expected Jacobian of the aggregate moments, $M_t$ is the Jacobian of the micro-moment model, $V_t$ is the conditional covariance of the micro observations given $\mathcal M$, and $r_t=\lim T/N_t$.
--
--   This is the minimization step in the proof of Proposition 2: conditionally on $\mathcal M$, the weights (31) minimize the variance over all weights satisfying (29).
--
--   **Formalization Note** The variances are the mission's `case1Variance` and `case1ClassVariance`, and (29) is `Case1OrthogonalWeights`. The inequality holds almost surely because $M_t$ and $V_t$ are random ($\mathcal M$-measurable).
-- source:
--   arXiv:2601.05374v2 (From Unstructured Data to Demand Counterfactuals), Proposition 2, p. 37 (PDF 38), and its proof, p. 48 (PDF 49): minimizing Var(k_t)+c'Vc-2c'K+Σ r_t d_t'V_t d_t subject to (29) gives (31) and the variance (27).

import Definitions.hex_81.hex_8e.Def_UnstructuredDemand_Case1

set_option autoImplicit false

open MeasureTheory

namespace UnstructuredDemand

theorem case1_variance_lower_bound
    {Ω : Type*} [MeasurableSpace Ω] (dγ dz dm dMarket τ : ℕ)
    (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (hA1 : Case1Assumption1 E μ) (c : Ω → Vec dz) (d : Ω → Fin τ → Vec dm)
    (hcd : Case1OrthogonalWeights E μ c d) :
    ∀ᵐ w ∂μ, case1Variance E μ w ≤ case1ClassVariance E μ c d w := by sorry

end UnstructuredDemand
