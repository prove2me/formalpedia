-- Prove2me | Theorems.hex_e8.hex_0d.Thm_Chemotaxis_Paper3_intervalDomainM_rectangleLogGap_tendsto_zero_of_weighted_strong3
-- name    : Chemotaxis.Paper3.intervalDomainM_rectangleLogGap_tendsto_zero_of_weighted_strong3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:02:00.094835+00:00
-- url     : https://prove2.me/theorems/e80d523e-67e6-5065-85ed-087ea68496ae
-- title:
--   Conditional vanishing of the clamped logarithmic gap under a weighted chemotaxis threshold
-- statement:
--   Let $u(t,y)$ be the population density and $v(t,y)$ the chemical concentration of a global classical solution on the unit interval $[0,1]$. The population density is bounded uniformly in time and space and is pointwise positive for every $t>0$ and $0<y<1$. For positive times the chemical concentration is nonnegative, and the classical equations in the spatial interior are
--   $$
--   u_t=u_{yy}-\chi_0\partial_y\bigl(u^m(1+v)^{-\beta}v_y\bigr)+u(a-bu^\alpha),\qquad 0=v_{yy}-\mu v+\nu u^\gamma.
--   $$
--   Subscripts denote partial derivatives in time $t$ or space $y$. Both first spatial derivatives vanish at $y=0$ and $y=1$. The real parameters $a,b>0$ are the growth and damping coefficients, $\alpha>0$ is the damping exponent, $m\ge 1$ is the density exponent in the chemotactic flux, $\beta\ge 0$ is the sensitivity exponent, $\chi_0\ge 0$ is the chemotactic coefficient, $\mu>0$ is the chemical decay rate, $\nu>0$ is the chemical production coefficient, and $\gamma\ge 1$ is the production exponent. The parameter data also include a positive integer $N$, which does not enter the interval equations. Require $\alpha+1\ge m+\gamma$ if $\beta=0$ and $\alpha+1\ge m+2\gamma$ otherwise.
--
--   Let $u_*=(a/b)^{1/\alpha}$ and $v_*=(\nu/\mu)u_*^\gamma$ be the positive constant equilibrium density and concentration. Let $M_0$ be the normalized unit-interval Neumann resolvent gradient constant, equal to $\sqrt{\mu}$ times the unit-interval resolvent gradient oscillation constant for $-\partial_{yy}+\mu$. For the normalized chemical concentration $v/v_*$, the gradient estimate has coefficient $M_0\sqrt{\mu}$ multiplying the oscillation of the normalized source $(u/u_*)^\gamma$, where oscillation means spatial maximum minus spatial minimum.
--
--   The result is conditional on a positive starting time $t_0$ and a nonnegative real weight $w$ satisfying
--   $$
--   0<\chi_0w<\frac{a}{\nu u_*^{m+\gamma-1}(2+\beta v_*M_0^2)}.
--   $$
--   For every $t\ge t_0$ and every $y\in[0,1]$, both $(1+v(t,y))^{-\beta}\le w$ and $(1+v(t,y))^{-\beta-1}\le w$ must hold. Under these assumptions,
--   $$
--   \lim_{t\to+\infty}\left[\log\max\{u_*,\max_{y\in[0,1]}u(t,y)\}-\log\min\{u_*,\min_{y\in[0,1]}u(t,y)\}\right]=0.
--   $$
--   The logarithms are natural, and the outer maximum and minimum include the equilibrium density as an additional candidate.
--
--   This result gives a sufficient weighted smallness condition for the logarithmic separation between the upper and lower equilibrium-clamped density bounds to vanish at large times.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMRectangleGlobal.lean, lines 491-642, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_45.hex_17.Def_Chemotaxis_Paper3_IntervalDomainRectangleLogGap
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Filter Set Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis
open Chemotaxis.Paper3

theorem Chemotaxis.Paper3.intervalDomainM_rectangleLogGap_tendsto_zero_of_weighted_strong3
    (p : CM2Params) (hm : 1 ≤ p.m)
    (ha : 0 < p.a) (hb : 0 < p.b)
    (hγ : 1 ≤ p.γ)
    (hrel : p.α + 1 ≥ p.m + p.γ +
      (if p.β = 0 then 0 else p.γ))
    (start weight : ℝ) (hstart : 0 < start) (hweight_nonneg : 0 ≤ weight)
    (hχnonneg : 0 ≤ p.χ₀)
    (hχweightpos : 0 < p.χ₀ * weight)
    (hχ : p.χ₀ * weight < chiStrong3Formula p
      (unitIntervalNormalizedResolverGradientConstant p)
      (positiveEquilibrium p ⟨ha, hb⟩).1
      (positiveEquilibrium p ⟨ha, hb⟩).2)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    (hweights : ∀ t, start ≤ t → ∀ y ∈ Icc (0 : ℝ) 1,
      (1 + intervalDomainLift (v t) y) ^ (-p.β) ≤ weight ∧
        (1 + intervalDomainLift (v t) y) ^ (-p.β - 1) ≤ weight) :
    Tendsto
      (intervalDomain_rectangleLogGap
        (positiveEquilibrium p ⟨ha, hb⟩).1 u)
      atTop (nhds 0) := by sorry
