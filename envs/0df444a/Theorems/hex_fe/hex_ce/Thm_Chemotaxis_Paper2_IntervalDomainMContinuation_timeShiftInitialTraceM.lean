-- Prove2me | Theorems.hex_fe.hex_ce.Thm_Chemotaxis_Paper2_IntervalDomainMContinuation_timeShiftInitialTraceM
-- name    : Chemotaxis.Paper2.IntervalDomainMContinuation.timeShiftInitialTraceM
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:56.488513+00:00
-- url     : https://prove2.me/theorems/fece714c-299d-5f0f-87f2-f2b48d0eebd4
-- title:
--   Right-continuity in the supremum norm of the time-shifted trace of a positive classical solution of a chemotaxis system on the unit interval
-- statement:
--   Fix parameters $\chi_0\in\mathbb R$, $\alpha,\gamma,m,\mu,\nu>0$ and $a,b,\beta\ge 0$. On the unit interval $[0,1]$ consider the system for a density $u$ and a signal concentration $v$
--
--   $$
--   u_t=u_{xx}-\chi_0\,\partial_x\Bigl(\frac{u^{m}\,v_x}{(1+v)^{\beta}}\Bigr)+u\,(a-b\,u^{\alpha}),\qquad 0=v_{xx}-\mu v+\nu u^{\gamma},
--   $$
--
--   with homogeneous Neumann conditions at $x=0$ and $x=1$. For $T>0$, a pair $(u,v)$ of real functions on $(0,T)\times[0,1]$ is called a positive classical solution on $(0,T)$ if the following hold.
--
--   1. $u(t,x)>0$ and $v(t,x)\ge 0$ for all $t\in(0,T)$ and $x\in[0,1]$.
--
--   2. For each $t\in(0,T)$ the functions $u(t,\cdot)$ and $v(t,\cdot)$ are twice continuously differentiable on $[0,1]$. For each $x\in[0,1]$ the functions $t\mapsto u(t,x)$ and $t\mapsto v(t,x)$ are differentiable on $(0,T)$. The functions $u$, $v$, $u_t$, $v_t$ are jointly continuous on $(0,T)\times[0,1]$.
--
--   3. The two equations above hold for all $t\in(0,T)$ and $x\in(0,1)$.
--
--   4. For each $t\in(0,T)$ the one-sided derivatives satisfy $u_x(t,0)=u_x(t,1)=0$ and $v_x(t,0)=v_x(t,1)=0$.
--
--   Let $(u,v)$ be a positive classical solution on $(0,T)$ and let $\tau$ be a time with $0<\tau<T$. Then for every $\varepsilon>0$ there is $\delta>0$ such that
--
--   $$
--   \sup_{x\in[0,1]}\bigl|u(t+\tau,x)-u(\tau,x)\bigr|<\varepsilon\qquad\text{for every } t\in(0,\delta).
--   $$
--
--   Equivalently, the shifted function $(t,x)\mapsto u(t+\tau,x)$ has the slice $u(\tau,\cdot)$ as its initial trace, that is, it converges to $u(\tau,\cdot)$ uniformly on $[0,1]$ as $t\to0^{+}$.
--
--   The result is the statement that a classical solution, restarted at an arbitrary positive time $\tau$ below $T$, takes its time-$\tau$ profile as initial datum in the supremum-norm sense. It is the compatibility property of the shifted solution with its initial datum that is needed when a solution is continued or restarted from a later time.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMContinuationExtension.lean, lines 50-132, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis

theorem Chemotaxis.Paper2.IntervalDomainMContinuation.timeShiftInitialTraceM
    {p : CM2Params} {T τ : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hτ0 : 0 < τ) (hτT : τ < T) :
    InitialTrace intervalDomainM (u τ) (fun t x => u (t + τ) x) := by sorry
