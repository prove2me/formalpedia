-- Prove2me | Theorems.hex_f9.hex_21.Thm_Chemotaxis_Paper3_intervalDomain_infValue_v_isCoboundedUnder_of_positiveGlobalBoundedSolution
-- name    : Chemotaxis.Paper3.intervalDomain_infValue_v_isCoboundedUnder_of_positiveGlobalBoundedSolution
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:18:14.575545+00:00
-- url     : https://prove2.me/theorems/f9215bfd-2a06-58e5-989b-acc983dcc957
-- title:
--   Finiteness of the lower limit of the spatial infimum of the signal for positive global bounded solutions with linear flux
-- statement:
--   Let $\alpha,\gamma,\mu,\nu>0$, $a,b\ge 0$, $\beta\ge 0$ and $\chi_0\in\mathbb R$ be fixed parameters. On the unit interval $[0,1]$ consider the system for a density $u$ and a signal concentration $v$ with homogeneous Neumann conditions at $x=0$ and $x=1$ and with flux linear in $u$
--   $$
--   u_t=u_{xx}-\chi_0\,\partial_x\!\Bigl(\frac{u\,v_x}{(1+v)^{\beta}}\Bigr)+u\,(a-b\,u^{\alpha}),\qquad 0=v_{xx}-\mu v+\nu u^{\gamma}.
--   $$
--   A pair $(u,v)$ of real functions on $(0,T)\times[0,1]$ is called a positive classical solution on $(0,T)$ if the following hold. (a) $u(t,x)>0$ and $v(t,x)\ge 0$ for all $t\in(0,T)$ and $x\in[0,1]$. (b) For each $t\in(0,T)$ the functions $u(t,\cdot)$ and $v(t,\cdot)$ are twice continuously differentiable on $[0,1]$, with one-sided derivatives at the endpoints. For each $x\in[0,1]$ the functions $t\mapsto u(t,x)$ and $t\mapsto v(t,x)$ are differentiable on $(0,T)$ with continuous derivatives $u_t$ and $v_t$, and $u$, $v$, $u_t$, $v_t$ are jointly continuous on $(0,T)\times[0,1]$. (c) The two equations above hold for all $t\in(0,T)$ and $x\in(0,1)$. (d) For each $t\in(0,T)$ the one-sided derivatives satisfy $u_x(t,0)=u_x(t,1)=0$ and $v_x(t,0)=v_x(t,1)=0$.
--
--   A pair $(u,v)$ of real functions on $(0,\infty)\times[0,1]$ is called a positive global bounded solution if it is a positive classical solution on $(0,T)$ for every $T>0$, if there is a constant $M$ with $\sup_{x\in[0,1]}|u(t,x)|\le M$ for all sufficiently large $t$, and if $u(t,x)>0$ for all $t>0$ and $x\in(0,1)$.
--
--   Let $(u,v)$ be a positive global bounded solution. Let $\iota(t)=\inf_{x\in[0,1]}v(t,x)$, the spatial infimum of the signal at time $t$. Then there is a real number $\beta_0$ such that for every real $A>\beta_0$ the inequality $\iota(t)<A$ holds for arbitrarily large $t$. Equivalently, $\liminf_{t\to\infty}\iota(t)<\infty$.
--
--   The result is a coboundedness property of the spatial infimum of the signal along a positive global bounded solution of the linear-flux system, valid for every choice of the parameters in the stated ranges. It excludes the possibility that the infimum of $v(t,\cdot)$ eventually exceeds every level, and supplies a finiteness condition on the long-time behaviour of the signal minimum.
-- source:
--   Chemotaxis/Paper3/IntervalDomainPersistenceVCobounds.lean, lines 14-95, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_87.hex_11.Def_Chemotaxis_Paper3_PersistenceAndStabilityCriteria
import Mathlib

set_option maxSynthPendingDepth 3

open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis
open Chemotaxis.Paper3

theorem Chemotaxis.Paper3.intervalDomain_infValue_v_isCoboundedUnder_of_positiveGlobalBoundedSolution
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomain p u v) :
    IsCoboundedUnder GE.ge atTop
      (fun t => intervalDomain.infValue (v t)) := by sorry
