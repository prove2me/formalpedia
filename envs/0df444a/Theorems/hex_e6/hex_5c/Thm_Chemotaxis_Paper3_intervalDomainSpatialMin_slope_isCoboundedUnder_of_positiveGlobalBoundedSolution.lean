-- Prove2me | Theorems.hex_e6.hex_5c.Thm_Chemotaxis_Paper3_intervalDomainSpatialMin_slope_isCoboundedUnder_of_positiveGlobalBoundedSolution
-- name    : Chemotaxis.Paper3.intervalDomainSpatialMin_slope_isCoboundedUnder_of_positiveGlobalBoundedSolution
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:18:17.870912+00:00
-- url     : https://prove2.me/theorems/e65c61b0-bd6d-5342-965c-5ad43c8ed15a
-- title:
--   Finiteness of the lower right Dini derivative of the spatial minimum of a positive global bounded solution of a chemotaxis system on the unit interval
-- statement:
--   Let $\chi_0\in\mathbb R$, $\alpha,\gamma,\mu,\nu>0$, $a,b\ge0$ and $\beta\ge0$ be parameters.
--
--   On the unit interval $[0,1]$ consider the system for a density $u$ and a signal concentration $v$ with chemotactic flux linear in $u$
--
--   $$
--   u_t=u_{xx}-\chi_0\,\partial_x\!\Big(\frac{u\,v_x}{(1+v)^{\beta}}\Big)+u\,(a-b\,u^{\alpha}),\qquad 0=v_{xx}-\mu v+\nu u^{\gamma},
--   $$
--
--   with homogeneous Neumann conditions at $x=0$ and $x=1$. Here $\chi_0$ is the chemotactic sensitivity, $\beta$ the saturation exponent of the signal, $a$ and $b$ the growth and crowding rates, $\alpha$ the crowding exponent, $\mu$ the signal decay rate, $\nu$ the signal production rate and $\gamma$ the production exponent.
--
--   For $T>0$, a pair $(u,v)$ of real functions on $(0,T)\times[0,1]$ is called a positive classical solution on $(0,T)$ if the following hold.
--
--   1. $u(t,x)>0$ and $v(t,x)\ge 0$ for all $t\in(0,T)$ and $x\in[0,1]$.
--
--   2. For each $t\in(0,T)$ the functions $u(t,\cdot)$ and $v(t,\cdot)$ are twice continuously differentiable on $[0,1]$. For each $x\in[0,1]$ the functions $t\mapsto u(t,x)$ and $t\mapsto v(t,x)$ are differentiable on $(0,T)$ with continuous derivatives. The functions $u$, $v$, $u_t$ and $v_t$ are jointly continuous on $(0,T)\times[0,1]$.
--
--   3. The two equations above hold for all $t\in(0,T)$ and $x\in(0,1)$.
--
--   4. For each $t\in(0,T)$ the one-sided derivatives satisfy $u_x(t,0)=u_x(t,1)=0$ and $v_x(t,0)=v_x(t,1)=0$.
--
--   A pair $(u,v)$ is called a positive global bounded solution if $(u,v)$ is a positive classical solution on $(0,T)$ for every $T>0$, if $u>0$ on $(0,\infty)\times(0,1)$, and if there exist $M\in\mathbb R$ and $t_1\in\mathbb R$ with $\sup_{x\in[0,1]}|u(t,x)|\le M$ for all $t\ge t_1$.
--
--   In the definitions above the chemotactic flux is the one displayed, linear in $u$.
--
--   Let $(u,v)$ be a positive global bounded solution and write
--   $$
--   \underline u(t)=\inf_{x\in[0,1]}u(t,x)
--   $$
--   for the spatial minimum of the density. Then for every $t>0$ there is a real number $B_t$ with the following property. If $\sigma\in\mathbb R$ is such that
--   $$
--   \frac{\underline u(t+h)-\underline u(t)}{h}\ge\sigma\quad\text{for all sufficiently small }h>0,
--   $$
--   then $\sigma\le B_t$. Equivalently, the quotients $\big(\underline u(t+h)-\underline u(t)\big)/h$ do not tend to $+\infty$ as $h\downarrow0$, that is, $\liminf_{h\downarrow0}\big(\underline u(t+h)-\underline u(t)\big)/h<\infty$.
--
--   The result bounds the lower right Dini derivative of the spatial minimum $\underline u$ from above at every positive time. It is a qualitative bound with no explicit constant and it concerns the right difference quotient only.
-- source:
--   Chemotaxis/Paper3/IntervalDomainPersistenceSlopeCobound.lean, lines 13-90, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_e3.hex_6b.Def_Chemotaxis_Paper3_IntervalDomainPersistenceDiniCriterion
import Definitions.hex_87.hex_11.Def_Chemotaxis_Paper3_PersistenceAndStabilityCriteria
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper3

theorem Chemotaxis.Paper3.intervalDomainSpatialMin_slope_isCoboundedUnder_of_positiveGlobalBoundedSolution
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomain p u v) :
    ∀ t ∈ Set.Ioi (0 : ℝ),
      IsCoboundedUnder GE.ge (𝓝[>] (0 : ℝ))
        (fun h : ℝ =>
          (intervalDomainSpatialMin u (t + h) -
              intervalDomainSpatialMin u t) / h) := by sorry
