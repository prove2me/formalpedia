-- Prove2me | Theorems.hex_f3.hex_87.Thm_Chemotaxis_Paper3_paper3StrongDuhamelIntegrand_intervalIntegrable_generalM
-- name    : Chemotaxis.Paper3.paper3StrongDuhamelIntegrand_intervalIntegrable_generalM
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:25:00.842682+00:00
-- url     : https://prove2.me/theorems/f387ca20-0f22-53e1-ad55-4d91eec6bf51
-- title:
--   Conditional Bochner integrability of the weighted Duhamel integrand for a general positive flux exponent
-- statement:
--   Let $p$ consist of a positive integer dimension parameter $N$, positive real exponents $\alpha,\gamma,m$, positive signal decay and production coefficients $\mu,\nu$, a real chemotactic sensitivity coefficient $\chi_0$, nonnegative logistic coefficients $a,b$, and a nonnegative sensitivity attenuation exponent $\beta$. Let $u$ be the density and $v$ the signal in a classically regular solution on the unit interval with positive time horizon $T$. At every time $s\in(0,T)$ and every spatial point $x\in[0,1]$, assume $u(s,x)>0$ and $v(s,x)\ge0$. In the interior the equations are $u_s=u_{xx}-\chi_0\partial_x[u^m(1+v)^{-\beta}v_x]+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$. Subscripts denote partial derivatives. At $x=0$ and $x=1$, both spatial derivatives $u_x$ and $v_x$ vanish for $0<s<T$.
--
--   Fix a restart time $r$ and an evaluation time $t$ with $0<r\le t<T$, and a real spectral weight exponent $0<\sigma<1$. Assume that the constant equilibrium $(u_*,v_*)$ satisfies $u_*>0$, $v_*\ge0$, $u_*(a-bu_*^\alpha)=0$, and $\mu v_*=\nu u_*^\gamma$. Assume a full spectral gap of size $g>0$, meaning that the growth rate $\rho_n$ of the linearization at this equilibrium satisfies $\rho_n\le-g$ for every Neumann cosine mode $n\in\mathbb N_0$, including the constant mode. Here $\mathbb N_0$ denotes the nonnegative integers.
--
--   For each $s\in(r,t)$, define the exact nonlinear modal residual by $R_n(s)=S_n(s)-(\lambda_n+\rho_n)U_n(s)$, where $S_n(s)$ is the cosine coefficient of the chemotactic and logistic source with flux exponent $m$, $\lambda_n$ is the eigenvalue of the nonnegative Neumann Laplacian, and $U_n(s)$ is the cosine coefficient of $u(s,\cdot)-u_*$. Assume that for every such $s$ the sequence $(R_n(s))_{n\ge0}$ is square summable and that $(\sum_{n\ge0}|R_n(s)|^2)^{1/2}\le B$ for one real constant $B\ge0$. Regard the real coefficients as complex numbers.
--
--   Let $G(s)$ be the sequence with entries $w_{\sigma,n}e^{\rho_n(t-s)}R_n(s)$ on $(r,t)$ and zero outside that open window. The factor $w_{\sigma,n}$ is the unit-interval spectral weight of order $\sigma$ in mode $n$, and $e^{\rho_n(t-s)}$ is the diagonal linear evolution multiplier. Under these conditions $G$ is Bochner integrable on $[r,t]$ for Lebesgue measure with values in the Hilbert space $\ell^2(\mathbb N_0,\mathbb C)$ of square-summable complex sequences. In particular, with $\|\cdot\|_{\ell^2}$ denoting its norm,
--
--   $$
--   \int_r^t \|G(s)\|_{\ell^2}\,ds<\infty.
--   $$
--
--   The mathematical role is to make the weighted nonlinear Duhamel integral well defined in the coefficient Hilbert space for the $u^m$ chemotactic flux. The conclusion requires no specialization to $m=1$ and also covers $r=t$.
-- source:
--   Chemotaxis/Paper3/IntervalDomainStrongDuhamelGeneralM.lean, lines 234-357, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_43.hex_53.Def_Chemotaxis_Paper3_IntervalDomainStrongDuhamel
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.SectorialOperator
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper3.paper3StrongDuhamelIntegrand_intervalIntegrable_generalM
    {p : CM2Params} {T a t sigma uStar vStar gap B : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hat : a ≤ t) (htT : t < T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (hsigma : 0 < sigma) (hsigma1 : sigma < 1)
    (hN : ∀ s ∈ Set.Ioo a t, Summable fun n : ℕ =>
      ‖((paper3FullModeNonlinearRemainderCoeffM
        p uStar vStar u v s n : ℝ) : ℂ)‖ ^ 2)
    (hB : 0 ≤ B)
    (hNnorm : ∀ s ∈ Set.Ioo a t,
      coeffL2Norm (fun n =>
        ((paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v s n : ℝ) : ℂ)) ≤ B) :
    IntervalIntegrable
      (paper3StrongDuhamelIntegrand p u v heq hgap hsigma hN)
      volume a t := by sorry
