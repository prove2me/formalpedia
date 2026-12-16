-- Prove2me | Theorems.hex_fa.hex_8e.Thm_Chemotaxis_Paper3_intervalDomain_minimal_eventualC1_of_supCloseSlice_of_massGap
-- name    : Chemotaxis.Paper3.intervalDomain_minimal_eventualC1_of_supCloseSlice_of_massGap
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:01:47.728772+00:00
-- url     : https://prove2.me/theorems/fa8ec70c-2197-5e4a-bf6c-e634b4617703
-- title:
--   Conditional eventual exponential $C^1$ convergence for minimal chemotaxis on the unit interval
-- statement:
--   Consider the parabolic–elliptic chemotaxis system on $[0,1]$ with zero normal derivatives for the population density $u$ and the chemoattractant field $v$ at both endpoints. The model parameters satisfy $m=1$ and $a=b=0$, where $m$ is the diffusion exponent and $a$ and $b$ are the reaction coefficients. The parameter set has a positive integer dimension parameter $N$, positive exponents $\alpha$ and $\gamma$ for the reaction and signal production, respectively, positive signal decay and production coefficients $\mu$ and $\nu$, a real chemotactic sensitivity coefficient $\chi_0$, and a nonnegative sensitivity exponent $\beta$.
--
--   Let $u_*>0$ and $v_*\ge 0$ be the constant equilibrium values of $u$ and $v$. They satisfy $u_*(a-bu_*^\alpha)=0$ and $\mu v_*=\nu u_*^\gamma$. Assume a spectral gap $g>0$ for the linearization at this equilibrium on the subspace of perturbations with zero population mass. The spectral bound on the nonconstant Neumann modes is at most $-g$. Let $(u,v)$ be a global classical solution, classical on every finite positive-time interval, with $u$ uniformly bounded and $u(t,x)>0$ for every $t>0$ and $x\in(0,1)$. Assume that $\int_0^1 u(t,x)\,dx=u_*$ for every $t>0$, where $t$ is time and $x$ is position.
--
--   The convergence result is conditional on the following single-time smallness hypothesis. Let $\delta>0$ be the fixed supremum-norm threshold for entry into the local stability neighborhood in the fractional Neumann space of exponent $7/8$, chosen for the model parameters, equilibrium, and gap before the solution and slice time are specified. At a time $\tau>0$, assume $\sup_{x\in[0,1]}|u(\tau,x)-u_*|<\delta$. Then there exist a constant $C>0$, a decay rate $r>0$, and a starting time $t_0>0$, in that order, such that
--   $$
--   d_{C^1}\bigl(u(t,\cdot),u_*\bigr)+d_{C^1}\bigl(v(t,\cdot),v_*\bigr)\le C e^{-rt}\qquad\text{for every }t\ge t_0.
--   $$
--   Here $d_{C^1}$ is the spatial $C^1$ distance on $[0,1]$, with each equilibrium value interpreted as a constant function.
--
--   The result turns supremum-norm closeness of the population density at one positive time into an eventual exponential $C^1$ estimate for both fields, under the positive-time mass constraint and the nonconstant-mode spectral gap.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMinimalEventualConvergenceUpgrade.lean, lines 31-183, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c0.hex_f4.Def_Chemotaxis_Paper3_IntervalDomainMinimalWeakSupBasinEntry
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open Filter Topology Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper3.intervalDomain_minimal_eventualC1_of_supCloseSlice_of_massGap
    (p : CM2Params) (hm : p.m = 1) (ha0 : p.a = 0) (hb0 : p.b = 0)
    {uStar vStar gap : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearMassSpectralGap p uStar vStar gap)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomain p u v)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomain u uStar)
    {tau : ℝ} (htau : 0 < tau)
    (hclose :
      let sigma : ℝ := 7 / 8
      let witness := intervalDomainMassSupToStrongBasinEntry
        p (by norm_num : 3 / 4 < sigma) (by norm_num : sigma < 1)
          hm ha0 hb0 heq hgap
      let delta := Classical.choose witness
      SupCloseToConstant intervalDomain (u tau) uStar delta) :
    ∃ C > 0, ∃ rate > 0, ∃ t₀ > 0,
      EventualExponentialC1ConvergenceWith
        intervalDomain intervalDomainSectorialStabilityNorms
          u v uStar vStar C rate t₀ := by sorry
