-- Prove2me | Theorems.hex_e8.hex_b9.Thm_Chemotaxis_HigherDim_Existence_maximal_branch_finite_of_bounded_lifespan
-- name    : Chemotaxis.HigherDim.Existence.maximal_branch_finite_of_bounded_lifespan
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:05:29.531823+00:00
-- url     : https://prove2.me/theorems/e8b94690-858c-5d07-95a7-04290f5c9849
-- title:
--   Conditional finite lifespan and loss of a positive lower bound
-- statement:
--   Let $n$ be a natural number, $\Omega\subseteq\mathbb R^n$, and $\phi$ and $u_0$ be real scalar functions on $\mathbb R^n$. The function $\phi$ determines the normal used in the homogeneous Neumann conditions. The system has real parameters $\chi>0$ for chemotactic sensitivity, $0<m<1$ for the density exponent in the flux, $\alpha>0$ for the logistic damping exponent, $\beta\ge0$ for sensitivity decay, $\gamma>0$ for the signal production exponent, $\mu>0$ and $\nu>0$ for signal decay and production, and $a\ge0$ and $b\ge0$ for logistic growth and damping.
--
--   Here a positive classical solution with lifespan $T$ consists of real scalar fields $u$ and $v$ defined for real time and ambient spatial points. The density $u$ is jointly continuous and strictly positive on $[0,T)\times\overline\Omega$, with $u(0,x)=u_0(x)$ for every $x\in\overline\Omega$. At each $t\in(0,T)$, $u(t,\cdot)$ is twice continuously differentiable on $\overline\Omega$, its time derivative exists at every point of $\overline\Omega$, and that derivative is jointly continuous on $(0,T)\times\overline\Omega$. The density and the spatially twice continuously differentiable signal satisfy homogeneous Neumann conditions at each such time. In $\Omega$ they satisfy $\partial_t u=\Delta u-\chi\nabla\cdot(u^m\mathcal B(v))+u(a-bu^\alpha)$ and $0=\Delta v-\mu v+\nu u^\gamma$, where $\mathcal B(v)$ is the signal-dependent drift field, $\Delta$ is the spatial Laplacian, and $\nabla\cdot$ is spatial divergence.
--
--   The conclusion is conditional on real numbers $\tau$ and $M$ such that for every real $T$ and every positive classical solution pair on $[0,T)$ with initial density $u_0$, one has $T\le\tau$ and $u(t,x)\le M$ for every $t\in[0,T)$ and $x\in\overline\Omega$. Fix any maximal branch. Such a branch either has a positive finite lifespan with a positive classical solution and a terminal alternative of unbounded density above or arbitrarily small density, or consists of one coherent pair solving the system on every positive finite horizon.
--
--   1. The given branch is the finite branch with lifespan $T_{\max}>0$ and positive classical solution pair $(u,v)$ on $[0,T_{\max})$, together with its terminal alternative.
--   2. Its lifespan satisfies $T_{\max}\le\tau$, and its density satisfies $u(t,x)\le M$ for every $t\in[0,T_{\max})$ and $x\in\overline\Omega$.
--   3. For each positive threshold $\delta$ and each starting time $s$ before the endpoint, there is a later time $t$ and a point $x$ in the closure with density below that threshold.
--
--   $$
--   \forall\delta>0\quad\forall s\in[0,T_{\max})\quad\exists t\in(s,T_{\max})\quad\exists x\in\overline\Omega\quad u(t,x)<\delta.
--   $$
--
--   The uniform lifespan bound rules out a global branch, and the uniform upper bound rules out the upper-unboundedness alternative at the finite endpoint. The remaining conclusion is loss of a uniform positive lower bound near that endpoint.
-- source:
--   Chemotaxis/HigherDim/Existence/FiniteTimeVanishing.lean, lines 34-57, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_a9.hex_c1.Def_Chemotaxis_HigherDim_Existence_MaximalSolutionContinuation
import Mathlib

set_option maxSynthPendingDepth 3

open Set Filter Topology
open scoped ContDiff
open Chemotaxis
open Chemotaxis.HigherDim
open Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}

theorem Chemotaxis.HigherDim.Existence.maximal_branch_finite_of_bounded_lifespan
    (P : Parameters) (u₀ : Scalar n) {τ M : ℝ}
    (hlife : ∀ (T : ℝ) (u v : ℝ → Scalar n),
      IsSolution Ω φ P T u₀ u v →
        T ≤ τ ∧ ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ M)
    (branch : MaximalSolution Ω φ P u₀) :
    ∃ (Tmax : ℝ) (u v : ℝ → Scalar n) (hT : 0 < Tmax)
      (hsol : IsSolution Ω φ P Tmax u₀ u v)
      (halt : EndpointAlternative Ω Tmax u),
      branch = .finite Tmax u v hT hsol halt ∧
        Tmax ≤ τ ∧
        (∀ t ∈ Ico 0 Tmax, ∀ x ∈ closure Ω, u t x ≤ M) ∧
        ArbitrarilySmallNear Ω Tmax u := by sorry
