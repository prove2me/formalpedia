-- Prove2me | Theorems.hex_e6.hex_96.Thm_DynPrincipalAgent_HJB_simple_exp_martingale
-- name    : DynPrincipalAgent.HJB.simple_exp_martingale
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:00:28.984862+00:00
-- url     : https://prove2.me/theorems/e6963bab-a410-526e-8493-f14c0706a392
-- title:
--   Exponential martingale for simple integrands: $\mathbb E[e^{\int H dB-\frac12\int H^2}]=1$
-- statement:
--   The stochastic exponential of a simple integrand has unit mean.
--
--   Let $(\Omega,\mathcal F,P)$ carry a one-dimensional Brownian motion $B$, and let $\mathbb F$ be a filtration with $\mathcal F_s\subseteq\sigma(B_r:\ r\le s)$ for every $s\ge0$. Let $H=\sum_{i=0}^{r-1}\xi_i\mathbf 1_{(t_i,t_{i+1}]}$ be a simple integrand on $[0,T]$, with $0=t_0\le\dots\le t_r=T$ and each $\xi_i$ being $\mathcal F_{t_i}$-measurable. Then
--   $$\mathbb E^P\Big[\exp\Big(\sum_{i=0}^{r-1}\xi_i\,(B_{t_{i+1}}-B_{t_i})-\frac12\sum_{i=0}^{r-1}\xi_i^2\,(t_{i+1}-t_i)\Big)\Big]=1 .$$
--   No integrability of the $\xi_i$ is needed for this identity, which is an equality in $[0,\infty]$.
--
--   This is the elementary case of the statement that the Girsanov density $M^\alpha$ of the paper's weak formulation (2.3) is a true martingale. The exponent is $\int_0^T H\,dB-\frac12\int_0^T H^2\,dt$. The identity is the starting point for approximating Girsanov densities of general drifts.
--
--   **Formalization Note** The simple integrand is the platform's `Peng1990.SMP.SimpleIntegrand`, and $\sum_i\xi_i(B_{t_{i+1}}-B_{t_i})$ is its `integral` at time $T$. The expectation is a lower Lebesgue integral of a nonnegative function.
-- source:
--   Zhang–Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, p. 7, eq. (2.3) and the remark following it (the density M^α is a true martingale); elementary case for step integrands, cf. J. Zhang, Backward Stochastic Differential Equations, Springer 2017, Section 2.6 (Girsanov theorem).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem simple_exp_martingale {Ω : Type} [mΩ : MeasurableSpace Ω] (S : Setting Ω)
    {𝓕 : Filtration ℝ≥0 mΩ}
    (h𝓕 : ∀ s : ℝ≥0, 𝓕 s ≤ MeasurableSpace.comap (fun ω (r : Set.Iic s) => S.B r ω)
      MeasurableSpace.pi)
    {T : ℝ≥0} (H : SimpleIntegrand 𝓕 S.P T) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (H.integral S.B T ω - (1 / 2) *
      ∑ i : Fin H.r, (H.ξ i ω) ^ 2 * ((H.t i.succ - H.t i.castSucc : ℝ≥0) : ℝ))) ∂S.P = 1 := by sorry
end DynPrincipalAgent.HJB
