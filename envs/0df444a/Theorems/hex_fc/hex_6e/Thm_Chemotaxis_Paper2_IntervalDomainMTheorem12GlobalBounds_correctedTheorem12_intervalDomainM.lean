-- Prove2me | Theorems.hex_fc.hex_6e.Thm_Chemotaxis_Paper2_IntervalDomainMTheorem12GlobalBounds_correctedTheorem12_intervalDomainM
-- name    : Chemotaxis.Paper2.IntervalDomainMTheorem12GlobalBounds.correctedTheorem12_intervalDomainM
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:36.411368+00:00
-- url     : https://prove2.me/theorems/fc6e9fb1-1e3c-5d1c-af6c-8434ced6faba
-- title:
--   Conditional boundedness and critical global existence for nonlinear chemotaxis on the unit interval
-- statement:
--   Let $x$ denote position in $[0,1]$ and let $t$ denote time. The population density $u$ and chemical concentration $v$ satisfy the parabolic–elliptic system
--
--   $$
--   \begin{aligned}
--    u_t &= u_{xx}-\chi_0\partial_x\left(\frac{u^m v_x}{(1+v)^\beta}\right)+u(a-bu^\alpha),\\
--    0 &= v_{xx}-\mu v+\nu u^\gamma
--    \qquad (0<x<1).
--   \end{aligned}
--   $$
--
--   Subscripts denote partial derivatives. At every positive time of existence, both spatial derivatives $u_x$ and $v_x$ vanish at each endpoint, with right derivatives at $0$ and left derivatives at $1$. On any finite solution interval $(0,T)$ with $T>0$, the fields are twice continuously differentiable in space on $(0,1)$ at each time and continuously differentiable in time at each point of $[0,1]$, with jointly continuous time derivatives in the interior. They satisfy $u>0$ and $v\ge 0$ throughout $(0,T)\times[0,1]$.
--
--   The real parameters $m$, $\alpha$, and $\gamma$ are the strictly positive exponents in the chemotactic flux, population damping, and chemical production, respectively. The chemical decay and production coefficients $\mu$ and $\nu$ are strictly positive. The population growth and damping coefficients $a$ and $b$ and the sensitivity attenuation exponent $\beta$ are nonnegative. The chemotactic coefficient $\chi_0$ is real, with no sign restriction imposed. Let $N$ be the positive integer dimension parameter entering the threshold. The spatial domain remains the unit interval, and no equality $N=1$ is assumed.
--
--   Both conclusions are conditional on $a=0$ or $b>0$, and on $\beta\ge 1$. Define the critical sensitivity threshold by
--
--   $$
--   \chi_\beta=\frac{2(2\beta-1)}{\max\{2,\gamma N\}}.
--   $$
--
--   In each regime below, the assertion applies to every bounded continuous initial density $u_0$ on $[0,1]$ with $\inf_{x\in[0,1]}u_0(x)>0$. Each maximal continuation branch has uniform initial trace $u(t,\cdot)\to u_0$ as $t\downarrow 0$. A global branch satisfies the stated solution conditions on every finite positive time interval. A finite branch has a finite maximal time $T_{\max}>0$ and satisfies the solution conditions on $(0,T_{\max})$. It has either arbitrarily large interior values of $u$ or arbitrarily small positive interior values of $u$ over that time interval. If $m\ge 1$, the arbitrarily large values are required.
--
--   1. If $0<m<1$, at least one maximal continuation branch exists, and every such branch is bounded in population density. On a finite branch this means that some finite constant bounds $\sup_{x\in[0,1]}|u(t,x)|$ for every $0<t<T_{\max}$. On a global branch it means that some finite constant bounds the same supremum for all sufficiently large $t$.
--   2. If $m=1$ and $\chi_0<\chi_\beta$, at least one maximal continuation branch exists, and every such branch is global with the eventual uniform bound on population density described above.
--
--   The corrected result excludes the case $a>0$ with $b=0$ and gives both existence and a bound for every maximal branch in the range $0<m<1$. It does not assert global existence in that range. In the critical case it guarantees global continuation and eventual uniform boundedness of the population density on every maximal branch under the strict sensitivity threshold.
--
--   See also Chen–Ruau–Shen I (arXiv 2512.14858v1), Theorem 1.2, PDF p. 8.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMTheorem12GlobalBoundsAndExistence.lean, lines 106-119, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis

theorem Chemotaxis.Paper2.IntervalDomainMTheorem12GlobalBounds.correctedTheorem12_intervalDomainM
    (p : CM2Params) :
    CorrectedTheorem_1_2 intervalDomainM p := by sorry
