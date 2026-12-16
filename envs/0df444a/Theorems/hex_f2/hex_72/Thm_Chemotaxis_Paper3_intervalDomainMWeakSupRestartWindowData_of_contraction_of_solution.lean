-- Prove2me | Theorems.hex_f2.hex_72.Thm_Chemotaxis_Paper3_intervalDomainMWeakSupRestartWindowData_of_contraction_of_solution
-- name    : Chemotaxis.Paper3.intervalDomainMWeakSupRestartWindowData_of_contraction_of_solution
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:51:09.854208+00:00
-- url     : https://prove2.me/theorems/f272c0f2-4545-5c8c-ad98-b9562e9dd1f7
-- title:
--   Conditional short-window restart near a positive homogeneous equilibrium
-- statement:
--   Consider the parabolic–elliptic chemotaxis system on $I=[0,1]$. At interior points and positive times the population density $u$ and chemical concentration $v$ satisfy
--   $$
--   u_t=u_{xx}-\chi_0\partial_x\!\left(\frac{u^m v_x}{(1+v)^\beta}\right)+f(u),\qquad 0=v_{xx}-\mu v+\nu u^\gamma,\qquad f(s)=s(a-bs^\alpha).$$
--   Here $t$ is time and $x$ is position. Both spatial derivatives $u_x$ and $v_x$ vanish at $x=0,1$. The sensitivity $\chi_0$ is real. The growth and damping coefficients $a,b$ and the sensitivity exponent $\beta$ are nonnegative. The reaction, production, and mobility exponents $\alpha,\gamma,m$ and the chemical decay and production coefficients $\mu,\nu$ are positive. The model parameters also include a positive integer $N$, which does not enter the interval equations. Let $(u_*,v_*)$ be spatially constant with $u_*>0$, $v_*\ge0$, $f(u_*)=0$, and $\mu v_*=\nu u_*^\gamma$.
--
--   The result is conditional on a window length $T>0$, a reaction Lipschitz constant $L>0$, and a tolerance $0<\delta\le u_*/16$. For every real $r,s$ with $|r|\le 3u_*/2$ and $|s|\le 3u_*/2$, require $|f(r)-f(s)|\le L|r-s|$. Require also
--   $$|\chi_0|K_{\mathrm h}(2\sqrt T)K_{\mathrm c}+TL<\frac14,$$
--   where $K_{\mathrm h}$ is the supremum-norm gradient estimate constant for the Neumann heat operator and $K_{\mathrm c}$ is the supremum-norm Lipschitz constant for the chemotactic contribution on the prescribed positive tube determined by the model and $u_*$. Let $u_0$ be continuous and bounded on $I$, strictly positive on $(0,1)$, and satisfy $\sup_{x\in I}|u_0(x)-u_*|<\delta$. Let $(u,v)$ be a classical solution on $0<t<H$ with $5T/4<H$, strictly positive $u$ and nonnegative $v$ on the closed interval at each such time. Its initial trace must be $u_0$ in the supremum norm. Thus for every $\varepsilon>0$ there is an $\eta>0$ such that $\sup_{x\in I}|u(t,x)-u_0(x)|<\varepsilon$ whenever $0<t<\eta$.
--
--   1. There exists a restart time $\tau$ with $0<\tau\le T/4$ and $\tau<T/2$. The shifted population trajectory $U(r,x)=u(\tau+r,x)$ on the full window $0\le r\le T$ has a mild formulation from the initial profile $u(\tau,\cdot)$ in the conjugated Neumann heat formulation for general $m$. Its tube has the prescribed positive lower level associated with $u_*$ and upper level $3u_*/2$.
--   2. For the same restart time and every elapsed time $r$ and point $x$ in the window,
--   $$|U(r,x)-u_*|\le4\delta\qquad (0\le r\le T,\ x\in I).$$
--
--   This result places a segment of an existing classical trajectory in a positive mild-solution window and controls its deviation from the equilibrium throughout that window.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMWeakSupBootstrap.lean, lines 224-534, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8f.hex_23.Def_Chemotaxis_Paper3_EventualExponentialStability
import Definitions.hex_a8.hex_74.Def_Chemotaxis_Paper3_IntervalDomainMWeakSupBootstrap
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz (powerLip powerLip_nonneg)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.PDE
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper3.intervalDomainMWeakSupRestartWindowData_of_contraction_of_solution
    (p : CM2Params) {uStar vStar T CL delta H : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hT : 0 < T) (hCL : 0 < CL)
    (hCLlip : ∀ r s : ℝ,
      |r| ≤ intervalDomainMWeakSupConeCeiling uStar →
      |s| ≤ intervalDomainMWeakSupConeCeiling uStar →
      |r * (p.a - p.b * r ^ p.α) -
        s * (p.a - p.b * s ^ p.α)| ≤ CL * |r - s|)
    (hcontract :
      intervalDomainMWeakSupContractionCoefficient p uStar CL T < 1 / 4)
    (hdelta : 0 < delta) (hdeltaStar : delta ≤ uStar / 16)
    {u₀ : intervalDomainPoint → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hclose : SupCloseToConstant intervalDomainM u₀ uStar delta)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p H u v)
    (hHT : 5 * T / 4 < H)
    (htrace : InitialTrace intervalDomainM u₀ u) :
    Nonempty (IntervalDomainMWeakSupRestartWindowData
      p uStar T delta u) := by sorry
