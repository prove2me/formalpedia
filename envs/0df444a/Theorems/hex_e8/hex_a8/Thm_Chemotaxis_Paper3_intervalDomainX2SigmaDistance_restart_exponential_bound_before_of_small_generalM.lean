-- Prove2me | Theorems.hex_e8.hex_a8.Thm_Chemotaxis_Paper3_intervalDomainX2SigmaDistance_restart_exponential_bound_before_of_small_generalM
-- name    : Chemotaxis.Paper3.intervalDomainX2SigmaDistance_restart_exponential_bound_before_of_small_generalM
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:51:12.638612+00:00
-- url     : https://prove2.me/theorems/e8a87f0b-0dd5-5d2a-af92-06c5e8defe55
-- title:
--   Conditional finite-horizon exponential decay for general density powers
-- statement:
--   Let $(u,v)$ be a classical population and signal pair on the closed unit interval $I=[0,1]$ for $0<t<T$, where $T>0$ is the solution horizon. Throughout this time interval, $u>0$ and $v\ge 0$ on $I$. For $x\in(0,1)$ the equations are $u_t=u_{xx}-\chi_0\partial_x\bigl(u^m v_x/(1+v)^\beta\bigr)+f(u)$ and $0=v_{xx}-\mu v+\nu u^\gamma$, with $u_x=v_x=0$ at both endpoints. Here $x$ is position, $t$ is time, subscripts denote derivatives, and $f(r)=r(A-Br^\alpha)$ is the reaction at density $r$. The reaction coefficients satisfy $A,B\ge 0$, the reaction exponent $\alpha$, the signal production exponent $\gamma$, and the flux density exponent $m$ are positive, the signal decay and production coefficients $\mu$ and $\nu$ are positive, the sensitivity $\chi_0$ is real, and the signal attenuation exponent $\beta$ is nonnegative. The model also carries a positive integer dimension parameter $N$, while the domain here is fixed to $I$. Let $u_*>0$ and $v_*\ge 0$ be constant population and signal equilibrium values with $f(u_*)=0$ and $\mu v_*=\nu u_*^\gamma$.
--
--   For $3/4<\sigma<1$, write $D_\sigma(w)$ for the strong spectral distance of a population profile $w$ from $u_*$. It is the square root of the sum of squared Neumann cosine coefficients of $w-u_*$ weighted by $(1+\lambda_n)^{2\sigma}$, where $\lambda_n=(n\pi)^2$ is the Neumann eigenvalue of the negative second derivative for mode $n=0,1,2,\ldots$. The distance uses the convention that a nonsummable series is assigned zero. Let $g>0$ be a full spectral gap, meaning that every unit-interval Neumann mode of the linearization at $(u_*,v_*)$, including the constant mode, has growth rate at most $-g$.
--
--   The decay estimate is conditional on a restart time $s_0$ with $0<s_0<T$ and a radius $R>0$ with $D_\sigma(u(s_0,\cdot))\le R/2$. Let $R_+$ be the strong positivity radius at $u_*$, $E_\sigma$ the bound from the strong spectral norm to the $C^1$ norm of the profile and its first spatial derivative, and $P$ the power factor for the general $m$ nonlinearity at $u_*$ for the given model parameters. Require $R\le\min\{R_+,1/E_\sigma,1/(P E_\sigma)\}$. Let $Q_m$ be the full quadratic remainder constant for the general $m$ flux and reaction, using uniform estimates for the signal and the logistic Taylor remainder at the equilibrium. The uniform strong quadratic estimate uses $C_m=(Q_m+1)P E_\sigma^2$. Define $B_*=1+|\chi_0\nu\gamma u_*^{m+\gamma-1}/(1+v_*)^\beta|$ and $S=\bigl(\sigma/[\exp(1)g/(2(g+B_*))]\bigr)^\sigma$, the strong linear smoothing constant. Require $S C_m R^2 K_\sigma(g/2-g/4)\le R/4$, where $K_\sigma(d)=d^{\sigma-1}\Gamma(1-\sigma)$ is the integrated singular kernel mass for damping $d>0$ and $\Gamma$ is the gamma function.
--
--   For every elapsed time $\tau\ge 0$ with $s_0+\tau<T$, the conclusion is
--   $$
--   D_\sigma\bigl(u(s_0+\tau,\cdot)\bigr)\le R\exp\bigl(-g\tau/4\bigr).
--   $$
--   Here $u(s_0+\tau,\cdot)$ is the spatial population profile at the indicated time and $\exp$ is the exponential function.
--
--   The estimate turns a sufficiently small strong spectral deviation at a positive restart time into an explicit decay bound for the population on the remaining interval of classical existence. It does not extend the solution horizon.
-- source:
--   Chemotaxis/Paper3/IntervalDomainFiniteStrongBootstrapGeneralM.lean, lines 16-187, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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

theorem Chemotaxis.Paper3.intervalDomainX2SigmaDistance_restart_exponential_bound_before_of_small_generalM
    {p : CM2Params} {T sigma uStar vStar gap a radius : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (haT : a < T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (hsigmaStrong : 3 / 4 < sigma) (hsigma1 : sigma < 1)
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
    ∀ tau, 0 ≤ tau → a + tau < T →
      intervalDomainX2SigmaDistance sigma uStar (u (a + tau)) ≤
        radius * Real.exp (-(gap / 4) * tau) := by sorry
