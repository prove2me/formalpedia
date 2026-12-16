-- Prove2me | Theorems.hex_db.hex_ee.Thm_Chemotaxis_Paper2_IntervalDomainMMinPersistence_hbdry_right_M_of_chemDiv_limit
-- name    : Chemotaxis.Paper2.IntervalDomainMMinPersistence.hbdry_right_M_of_chemDiv_limit
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:22:14.34609+00:00
-- url     : https://prove2.me/theorems/dbee07e2-9cba-558d-9299-825fb2218b15
-- title:
--   Conditional growth bound at a right endpoint minimum
-- statement:
--   Let $u$ be the population density and $v$ the chemical concentration of a classical solution on the closed unit interval $[0,1]$ with real time horizon $T>0$. At every time $t\in(0,T)$, both fields are $C^2$ in the spatial interior and $C^1$ in time at fixed spatial points, including the endpoints. On the closed interval, $u>0$ and $v\ge0$. In the spatial interior the equations are $\partial_t u=\partial_{xx}u-\chi_0\partial_x[u^m(1+v)^{-\beta}\partial_xv]+u(a-bu^\alpha)$ and $0=\partial_{xx}v-\mu v+\nu u^\gamma$. Both fields satisfy homogeneous Neumann conditions at $x=0$ and $x=1$. Here $x$ is the spatial coordinate, $\partial_t$ and $\partial_x$ denote time and spatial differentiation, and $\partial_{xx}$ denotes second spatial differentiation.
--
--   The parameters include a positive integer $N$ and real coefficients and exponents. The flux exponent satisfies $m\ge1$, the sensitivity exponent satisfies $\beta\ge0$, and the chemotactic coefficient $\chi_0$ has no sign restriction. The logistic growth and damping coefficients satisfy $a,b\ge0$, and the damping exponent satisfies $\alpha>0$. The chemical removal coefficient $\mu$, production coefficient $\nu$, and production exponent $\gamma$ are positive.
--
--   Fix a real time $s$ with $0<s<T$ and a real ceiling $M\ge0$ such that $u(s,x)\le M$ for every $x\in[0,1]$. Assume that $u(s,1)=\inf_{x\in[0,1]}u(s,x)$, where $\inf$ denotes the spatial infimum. Suppose that the chemotactic divergence $\partial_x[u^m(1+v)^{-\beta}\partial_xv]$ at time $s$ tends to $u(s,1)g$ as $x\to1$ through $(0,1)$, for a real number $g$ satisfying $|g|\le M^{m-1}K(\beta,B)$. Here $|g|$ is the absolute value, $B=\nu M^\gamma$, and the flux coefficient is $K(\beta,B)=\beta(2B)^2+2B$. Conditional on these hypotheses, the endpoint time derivative satisfies
--   $$
--   G(M)\inf_{x\in[0,1]}u(s,x)\le \partial_t u(s,1).
--   $$
--   The coefficient $G(M)$ is the net linear growth rate for the fixed model parameters, namely $a$ minus the combined chemotactic and logistic slope bound associated with the ceiling $M$.
--
--   This inequality bounds the time derivative at the fixed right endpoint when it attains the spatial infimum. It does not identify that derivative with the time derivative of the spatial infimum.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMBoundaryHamilton.lean, lines 256-431, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_14.hex_c7.Def_Chemotaxis_Paper2_IntervalDomainMChemDivBoundaryLimit
import Definitions.hex_b1.hex_e2.Def_Chemotaxis_Paper2_IntervalDomainMChemDivCritical
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Set Filter Topology
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainMMinPersistence

theorem Chemotaxis.Paper2.IntervalDomainMMinPersistence.hbdry_right_M_of_chemDiv_limit
    {p : CM2Params} {T s M gchem : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hm : 1 ≤ p.m)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hs0 : 0 < s) (hsT : s < T) (hM : 0 ≤ M)
    (hu_le : ∀ x : intervalDomainPoint, u s x ≤ M)
    (hargmin : intervalDomainLift (u s) 1 =
      sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1))
    (hchem_lim : Tendsto (boundaryChemDivMReal p (u s) (v s))
      (nhdsWithin 1 (Set.Ioo (0 : ℝ) 1))
      (nhds (intervalDomainLift (u s) 1 * gchem)))
    (hgchem : |gchem| ≤ M ^ (p.m - 1) *
      Chemotaxis.MinPersistenceAtoms.fluxCoeffConst p.β (p.ν * M ^ p.γ)) :
    generalMMinGrowthRate p M *
        sInf (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) ≤
      deriv (fun r => intervalDomainLift (u r) 1) s := by sorry
