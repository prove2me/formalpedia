-- Prove2me | Theorems.hex_f9.hex_ea.Thm_Chemotaxis_Paper3_intervalDomainMassX2SigmaDistance_restart_exponential_bound_of_small_generalM
-- name    : Chemotaxis.Paper3.intervalDomainMassX2SigmaDistance_restart_exponential_bound_of_small_generalM
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:51:40.560645+00:00
-- url     : https://prove2.me/theorems/f9eafd90-0cd4-56f8-bd7d-de3808df5f72
-- title:
--   Conditional global exponential restart estimate for a general chemotactic flux power
-- statement:
--   Let the population density $u$ and the chemical concentration $v$ form a global classical parabolic–elliptic solution on $[0,1]$, meaning that they satisfy the classical solution conditions on every finite positive time interval. In particular, $u(t,x)>0$ and $v(t,x)\ge 0$ for every $t>0$ and $x\in[0,1]$. For $t>0$ and $x\in(0,1)$ the equations are $u_t=u_{xx}-\chi_0\partial_x(u^m(1+v)^{-\beta}v_x)+u(A-Bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$. Here $t$ is time, $x$ is position, and the subscripts denote partial derivatives. Both $u_x$ and $v_x$ vanish at $x=0,1$ for every $t>0$. The model parameters include a positive integer dimension parameter, while the spatial domain in this statement is the unit interval. The flux power $m$, reaction exponent $\alpha$, production exponent $\gamma$, chemical degradation rate $\mu$, and production coefficient $\nu$ are positive. The sensitivity coefficient $\chi_0$ is real, the signal attenuation exponent $\beta$ is nonnegative, and the nonnegative reaction coefficients $A$ and $B$ are both zero.
--
--   Let $(u_*,v_*)$ be a constant equilibrium with $u_*>0$, $v_*\ge 0$, $u_*(A-Bu_*^\alpha)=0$, and $\mu v_*=\nu u_*^\gamma$. Assume that $\int_0^1 u(t,x)\,dx=u_*$ for every $t>0$. Let $g>0$ be a spectral gap in the sense that every nonconstant Neumann cosine mode of the mass-constrained linearization at $(u_*,v_*)$ has growth rate at most $-g$. Take $3/4<\sigma<1$ and write $D_\sigma(w,u_*)$ for the strong spectral distance of a population profile $w$ from $u_*$, given by the square root of the sum of the squared Neumann cosine coefficients of $w-u_*$ weighted by the unit-parameter fractional-power energy weights of order $\sigma$.
--
--   Choose a restart time $a>0$ and a radius $r>0$. Let $R_{\mathrm{pos}}$ be the spectral positivity radius about $u_*$, let $E_\sigma$ be the spectral-to-$C^1$ bound controlling a perturbation and its first spatial derivative, and let $P$ be the model-dependent scaling factor for the nonlinear power estimates at $u_*$. Require $r\le\min\{R_{\mathrm{pos}},E_\sigma^{-1},(P E_\sigma)^{-1}\}$. Use the linear smoothing constant $S=(2\sigma(g+H)/(e g))^\sigma$, where $H=1+|\chi_0\nu\gamma u_*^{m+\gamma-1}/(1+v_*)^\beta|$ and $e$ is the base of the natural exponential. The fixed quadratic bound for the nonlinear remainder is $C=(Q+1)P E_\sigma^2$, where $Q$ is the full quadratic estimate constant for the general flux power at the equilibrium, incorporating the elliptic signal estimate and the reaction Taylor estimate. Assume $SCr^2(g/2-g/4)^{\sigma-1}\Gamma(1-\sigma)\le r/4$, where $\Gamma$ is the Euler gamma function, and assume $D_\sigma(u(a,\cdot),u_*)\le r/2$.
--
--   Under these conditions, for every elapsed time $\tau\ge 0$,
--
--   $$
--   D_\sigma(u(a+\tau,\cdot),u_*)\le r\exp\!\left(-\frac{g}{4}\tau\right).
--   $$
--
--   This conditional estimate bounds the population perturbation at every time from the positive restart onward along an already global, mass-compatible solution. It retains the exponential rate $g/4$ for the general positive flux power under the stated power-dependent radius and quadratic smallness restrictions.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMinimalStrongBootstrapGeneralM.lean, lines 231-381, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ed.hex_93.Def_Chemotaxis_Paper3_EventualGlobalStability
import Definitions.hex_90.hex_96.Def_Chemotaxis_Paper3_IntervalDomainDuhamelConvolution
import Definitions.hex_24.hex_5e.Def_Chemotaxis_Paper3_IntervalDomainLinearizedNormSmoothing
import Definitions.hex_38.hex_61.Def_Chemotaxis_Paper3_IntervalDomainStrongSliceNonlinearEstimateGeneralM
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Filter
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper3.intervalDomainMassX2SigmaDistance_restart_exponential_bound_of_small_generalM
    {p : CM2Params} {sigma uStar vStar gap a radius : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (ha0 : p.a = 0) (hb0 : p.b = 0) (ha : 0 < a)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearMassSpectralGap p uStar vStar gap)
    (hsigmaStrong : 3 / 4 < sigma) (hsigma1 : sigma < 1)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomainM u uStar)
    (hradius : 0 < radius)
    (hradiusPositivity :
      radius ≤ intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM p sigma uStar)
    (hquadratic :
      (unitIntervalLinearizedStrongSmoothingConstant
          p uStar vStar gap sigma *
        intervalDomainX2SigmaUniformNemytskiiConstantGeneralM
          p sigma uStar vStar heq) * radius ^ 2 *
          reservedSingularKernelMass sigma (gap / 2 - gap / 4) ≤
        radius / 4)
    (hrestart :
      intervalDomainX2SigmaDistance sigma uStar (u a) ≤ radius / 2) :
    ∀ tau, 0 ≤ tau →
      intervalDomainX2SigmaDistance sigma uStar (u (a + tau)) ≤
        radius * Real.exp (-(gap / 4) * tau) := by sorry
