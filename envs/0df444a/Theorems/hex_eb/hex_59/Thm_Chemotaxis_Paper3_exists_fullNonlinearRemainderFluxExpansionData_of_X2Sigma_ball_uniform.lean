-- Prove2me | Theorems.hex_eb.hex_59.Thm_Chemotaxis_Paper3_exists_fullNonlinearRemainderFluxExpansionData_of_X2Sigma_ball_uniform
-- name    : Chemotaxis.Paper3.exists_fullNonlinearRemainderFluxExpansionData_of_X2Sigma_ball_uniform
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:13:13.831047+00:00
-- url     : https://prove2.me/theorems/eb59cf1e-b271-5bc6-aec4-9f7a66bd3a7f
-- title:
--   Conditional uniform quadratic bounds for the full nonlinear modal remainder
-- statement:
--   Let $T>0$ and let $u$ and $v$ be the population density and signal concentration of a classical parabolic elliptic solution on $[0,1]$ up to time $T$. At each time $\tau\in(0,T)$ the fields have classical regularity, $u(\tau,x)>0$ and $v(\tau,x)\geq0$ on the closed interval, and $\partial_xu=\partial_xv=0$ at both endpoints. In the open interval the equations are $\partial_\tau u=\partial_{xx}u-\chi_0\partial_x\bigl(u(1+v)^{-\beta}\partial_xv\bigr)+u(a-bu^\alpha)$ and $0=\partial_{xx}v-\mu v+\nu u^\gamma$. The result is conditional on the density exponent in the chemotactic flux being $m=1$. The real number $\chi_0$ is the chemotactic sensitivity, $\beta\geq0$ is the saturation exponent, $a,b\geq0$ are the logistic coefficients, $\alpha>0$ is the logistic exponent, $\mu>0$ is the signal decay rate, and $\nu>0$ and $\gamma>0$ are the signal production coefficient and exponent. The parameter set also includes a positive integer $N$ that does not enter the interval equations or the bounds.
--
--   Fix $t\in(0,T)$ and a real fractional order $\sigma$. Assume a constant equilibrium $(u_*,v_*)$ with $u_*>0$, $v_*\geq0$, $u_*(a-bu_*^\alpha)=0$, and $\mu v_*=\nu u_*^\gamma$. Write $w(x)=u(t,x)-u_*$ for the density perturbation and $d$ for the square root of its total fractional Neumann spectral energy of order $\sigma$ with unit shift, computed from the normalized cosine coefficients of $w$. Let $A_\sigma$ and $B_\sigma$ denote the value and first derivative trace constants for that spectral scale and set $E_\sigma=1+A_\sigma+B_\sigma$. Assume that the physical profile realizes the trace bounds $|w(x)|\leq A_\sigma d$ and $|\partial_xw(x)|\leq B_\sigma d$ on $[0,1]$. Assume also that $d\leq\min\{r_+(\sigma,u_*),1/E_\sigma\}$, where $r_+(\sigma,u_*)$ is the local spectral radius for keeping the density in the positive neighborhood of $u_*$. The reciprocal envelope in this restriction keeps $E_\sigma d$ at most one.
--
--   For a nonnegative integer $k$, let $R_k$ be the nonlinear residual in the $k$th density mode after subtracting the full diagonal linearized growth term about $(u_*,v_*)$ from the modal evolution. Write $c_k(g)$ for the normalized Neumann cosine coefficient of a profile $g$ on $[0,1]$, with $c_0(g)=\int_0^1 g(x)\,dx$ and $c_k(g)=2\int_0^1 g(x)\cos(k\pi x)\,dx$ for $k\geq1$. Let $C$ be the fixed signal bound controlling the linear and quadratic Neumann resolvent terms in value, first derivative, and elliptic second derivative. Let $K_F$ be the associated uniform $L^2$ constant for the nonlinear flux derivative with the signal eliminated, determined by the model parameters, the equilibrium, and $C$. Let $K_G$ be the fixed logistic Taylor constant on the same positive neighborhood.
--
--   Under these conditions there exist square integrable real profiles $F$ and $G$ and nonnegative amplitude and first derivative envelopes $M$ and $L$ with the following properties. The profile $F$ represents the nonlinear flux derivative before multiplication by $-\chi_0$, and $G$ represents the logistic remainder.
--
--   1. For every nonnegative integer $k$ the two profiles represent the full modal remainder. Their $L^2$ norms over $[0,1]$ are bounded by $K_FML$ and $K_GML$, respectively.
--
--   $$
--   R_k=c_k(-\chi_0F)+c_k(G),\qquad
--   \|F\|_{L^2(0,1)}\leq K_FML,\qquad
--   \|G\|_{L^2(0,1)}\leq K_GML.
--   $$
--
--   2. Both envelopes are exactly the common spectral envelope times the perturbation distance.
--
--   $$
--   M=L=E_\sigma d.
--   $$
--
--   3. The quadratic coefficient constant $Q$ associated with the two $L^2$ profile bounds is exactly
--
--   $$
--   Q=2\sqrt{2}\bigl(|\chi_0|K_F+K_G\bigr).
--   $$
--
--   The result represents the full modal residual by chemotactic and logistic profiles whose $L^2$ bounds use the product of two envelopes, each proportional to the same spectral distance. The coefficient constant is fixed by the model parameters and the equilibrium rather than by the particular profile in the prescribed ball.
-- source:
--   Chemotaxis/Paper3/IntervalDomainStrongSliceNonlinearEstimate.lean, lines 20-189, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_aa.hex_ca.Def_Chemotaxis_Paper3_IntervalDomainFluxExpansionNonlinearSnapshot
import Definitions.hex_4a.hex_8d.Def_Chemotaxis_Paper3_IntervalDomainFullModeDuhamel
import Definitions.hex_3f.hex_38.Def_Chemotaxis_Paper3_IntervalDomainFullNonlinearFluxExpansion
import Definitions.hex_34.hex_9c.Def_Chemotaxis_Paper3_IntervalDomainStrongEmbedding
import Definitions.hex_32.hex_67.Def_Chemotaxis_Paper3_IntervalDomainUniformNemytskiiConstants
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1

theorem Chemotaxis.Paper3.exists_fullNonlinearRemainderFluxExpansionData_of_X2Sigma_ball_uniform
    {p : CM2Params} {T t sigma uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hm : p.m = 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (Hreal : IntervalDomainX2SigmaRealizationBounds sigma uStar (u t))
    (hsmall : intervalDomainX2SigmaDistance sigma uStar (u t) ≤
      intervalDomainX2SigmaLocalNemytskiiRadius sigma uStar) :
    ∃ H : FullNonlinearRemainderFluxExpansionData
        (paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v t),
      H.flux.bounds.M =
          intervalDomainX2SigmaC1Envelope sigma *
            intervalDomainX2SigmaDistance sigma uStar (u t) ∧
        H.flux.bounds.L =
          intervalDomainX2SigmaC1Envelope sigma *
            intervalDomainX2SigmaDistance sigma uStar (u t) ∧
        H.toL2Data.quadraticConstant =
          paper3FluxExpansionFullQuadraticConstant p uStar vStar
            (paper3UniformSignalStrongConstant p uStar heq.u_pos)
            (paper3UniformLogisticTaylorConstant p heq) := by sorry
