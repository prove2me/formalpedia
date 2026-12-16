-- Prove2me | Theorems.hex_ff.hex_30.Thm_Chemotaxis_Paper3_Theorem_2_1_part3_intervalDomainM
-- name    : Chemotaxis.Paper3.Theorem_2_1_part3_intervalDomainM
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:18:14.014278+00:00
-- url     : https://prove2.me/theorems/ff30c877-7213-59e5-be4d-63c31a0876da
-- title:
--   Conditional asymptotic lower bounds for nonlinear chemotaxis on the unit interval
-- statement:
--   Let $N$ be a positive integer dimension parameter, with the spatial domain fixed to $(0,1)$ and closure $[0,1]$. Let $\alpha,\gamma,\mu,\nu$ be positive real numbers. The conclusion is conditional on the real parameters $a,b,\chi_0,m,\beta$ satisfying $a>0$, $b>0$, $\chi_0>0$, $m>1$, and $\beta\ge 1$. Here $a$ is the linear growth rate, $b$ is the damping coefficient, $\alpha$ is the damping exponent, $\chi_0$ is the chemotactic sensitivity coefficient, $m$ is the density exponent in the chemotactic flux, $\beta$ is the sensitivity decay exponent, $\mu$ is the chemical removal rate, $\nu$ is the chemical production coefficient, and $\gamma$ is the production exponent.
--
--   For every pair of real-valued functions $u$ and $v$ of real time $t$ and position $x\in[0,1]$, representing cell density and chemical concentration, respectively, assume the following conditions hold on every finite time interval $(0,T)$ with $T>0$. For each such time the spatial profiles are twice continuously differentiable on $(0,1)$. For each $x\in[0,1]$ the time profiles are differentiable with continuous time derivatives on $(0,T)$. The time derivative field of $u$ is jointly continuous on $(0,T)\times(0,1)$. Assume $u(t,x)>0$ and $v(t,x)\ge 0$ at every $x\in[0,1]$ and $0<t<T$. In the interior the pair satisfies
--   $$
--   \begin{aligned}
--    u_t &= u_{xx}-\chi_0\partial_x\left(\frac{u^m v_x}{(1+v)^\beta}\right)+u(a-bu^\alpha), \\
--    0 &= v_{xx}-\mu v+\nu u^\gamma .
--   \end{aligned}
--   $$
--   Subscripts denote partial derivatives, and $\partial_x$ denotes differentiation in space. At both endpoints and every $0<t<T$, the one-sided spatial derivatives of $u$ and $v$ vanish, using the right derivative at $0$ and the left derivative at $1$. Assume also that there exist a real bound $M$ and a time $t_0>0$ such that $\sup_{x\in[0,1]}|u(t,x)|\le M$ for every $t\ge t_0$.
--
--   For a real argument $s\ge 0$, set $\Theta(s)=s^s(1+s)^{-(1+s)}$, with $0^0=1$. Define the density bound $L$ by
--   $$
--    L=\left(\min\left\{1,\frac{a}{b+\chi_0\mu\Theta(\beta-1)}\right\}\right)^{\max\left\{\frac{1}{m-1},\frac{1}{\alpha}\right\}}.
--   $$
--   The conditional conclusions are as follows.
--
--   1. The spatial infimum of the cell density satisfies
--   $$
--    L\le \liminf_{t\to+\infty}\inf_{x\in[0,1]}u(t,x).
--   $$
--   2. The spatial infimum of the chemical concentration satisfies
--   $$
--    \frac{\nu}{\mu}L^\gamma\le \liminf_{t\to+\infty}\inf_{x\in[0,1]}v(t,x).
--   $$
--
--   These estimates quantify persistence by bounding the lower limits in time of the spatial infima over the entire closed interval. They give a parameter-dependent bound for the cell density and the corresponding bound for the chemical concentration.
--
--   See also Chen–Ruau–Shen II (arXiv 2604.02599v1), Theorem 2.1, PDF p. 10.
-- source:
--   Chemotaxis/Paper3/IntervalDomainPersistenceGeneralMPart3.lean, lines 55-58, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_87.hex_11.Def_Chemotaxis_Paper3_PersistenceAndStabilityCriteria
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper3

theorem Chemotaxis.Paper3.Theorem_2_1_part3_intervalDomainM
    (p : CM2Params) :
    Theorem_2_1_part3 intervalDomainM p := by sorry
