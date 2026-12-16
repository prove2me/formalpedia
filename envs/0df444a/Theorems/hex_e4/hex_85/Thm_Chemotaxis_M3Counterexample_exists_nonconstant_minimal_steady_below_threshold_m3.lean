-- Prove2me | Theorems.hex_e4.hex_85.Thm_Chemotaxis_M3Counterexample_exists_nonconstant_minimal_steady_below_threshold_m3
-- name    : Chemotaxis.M3Counterexample.exists_nonconstant_minimal_steady_below_threshold_m3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:16:38.704157+00:00
-- url     : https://prove2.me/theorems/e48529fd-96d5-586c-9f2b-acaefedbf5f0
-- title:
--   A nonconstant Neumann steady state below the first-mode linear threshold
-- statement:
--   There exists a real chemotactic sensitivity $\chi$ with $0<\chi<2(1+\pi^2)$, where $\pi$ is the circle constant and $2(1+\pi^2)$ is the first-mode linear threshold for the fixed system. For this $\chi$ there exist a population density $u$ and a signal concentration $v$, both real-valued functions on $\mathbb{R}$, with the following properties.
--
--   1. Both profiles are twice continuously differentiable and strictly positive at every point of $\mathbb{R}$. They satisfy the steady equations with cubic population dependence in the chemotactic flux at every $x\in\mathbb{R}$.
--
--   $$
--   \begin{aligned}
--   0 &= u''(x)-\chi\frac{d}{dx}\left(\frac{u(x)^3v'(x)}{1+v(x)}\right),\\
--   0 &= v''(x)-v(x)+u(x).
--   \end{aligned}
--   $$
--
--   Here $x$ is the spatial coordinate, and primes and $d/dx$ denote differentiation with respect to it.
--
--   2. Both profiles satisfy homogeneous Neumann conditions at the endpoints of the unit interval, so $u'(0)=u'(1)=v'(0)=v'(1)=0$.
--
--   3. The population has unit mass on $[0,1]$, so $\int_0^1 u(x)\,dx=1$.
--
--   4. The population profile is nonconstant on $\mathbb{R}$, meaning that there exist spatial points $x,y\in\mathbb{R}$ with $u(x)\ne u(y)$.
--
--   The result shows that strict subthreshold sensitivity does not force every positive classical Neumann steady state with unit population mass on $[0,1]$ to have a population profile that is constant on $\mathbb{R}$.
--
--   See also Chen–Ruau–Shen II (arXiv 2604.02599v1), Theorem 2.5, PDF p. 13.
-- source:
--   Chemotaxis/Paper3/MinimalSteadyWACounterexample.lean, lines 125-143, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_6e.hex_27.Def_Chemotaxis_Paper3_MinimalSteadyWABlowup
import Definitions.hex_a0.hex_b8.Def_Chemotaxis_Paper3_MinimalSteadyWACounterexample
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.M3Counterexample
open Filter Set Topology
open Chemotaxis.Wiener

theorem Chemotaxis.M3Counterexample.exists_nonconstant_minimal_steady_below_threshold_m3 :
    ∃ χ : ℝ, ∃ u v : ℝ → ℝ,
      0 < χ ∧
      χ < minimalChiLin ∧
      PositiveNeumannMinimalSteadyM3 χ u v ∧
      (∫ x in (0 : ℝ)..1, u x) = 1 ∧
      ¬ ∀ x y : ℝ, u x = u y := by sorry
