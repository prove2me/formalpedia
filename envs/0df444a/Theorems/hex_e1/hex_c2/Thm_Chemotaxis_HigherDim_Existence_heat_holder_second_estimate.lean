-- Prove2me | Theorems.hex_e1.hex_c2.Thm_Chemotaxis_HigherDim_Existence_heat_holder_second_estimate
-- name    : Chemotaxis.HigherDim.Existence.heat_holder_second_estimate
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:05:05.562173+00:00
-- url     : https://prove2.me/theorems/e1c21d76-9848-588d-bcad-d5cfadfaa9d2
-- title:
--   Conditional second-order Neumann heat estimate for Hölder data
-- statement:
--   Let $n$ be a positive integer and let $\Omega\subset\mathbb R^n$ be bounded, connected, and open. Assume $\Omega=\{\phi<0\}$ for a global $\phi\in C^\infty(\mathbb R^n)$ with $\nabla\phi\ne0$ on $\{\phi=0\}$. Let $H(t)$ be a given Neumann heat semigroup on $X=C(\overline\Omega)$ with identity at zero, strong continuity at nonnegative times, and an operator-norm derivative $H'(t)$ continuous at positive times. The evolution is spatially classical at positive times, solves the heat equation up to the boundary, and has zero outward normal derivative for the normal determined by $\phi$. It preserves nonnegativity and constants and contracts the supremum norm $\|\cdot\|_\infty$. Fix a real Hölder exponent $0<\theta<1$. The estimate is conditional on the datum $f\in X$ having finite Hölder seminorm, meaning that the quotients $|f(x)-f(y)|/|x-y|^\theta$ are bounded above over distinct points $x,y\in\overline\Omega$, where $|x-y|$ is the Euclidean distance. The norm $\|f\|_{C^{0,\theta}}$ is the supremum norm plus the supremum of these quotients. The norm $\|g\|_2$ is the sum of the supremum norms of $g$ and its first and second spatial derivatives, taken from within the domain and including their boundary values.
--
--   There exists a real $C>0$ such that for every time $0<t\le1$ and every $f\in X$ satisfying the Hölder condition,
--
--   $$
--   \|H(t)f\|_2+\|H'(t)f\|_\infty\le C t^{-1+\theta/2}\|f\|_{C^{0,\theta}}.
--   $$
--
--   This estimate quantifies the improvement in the short-time bound for the second-order spatial norm and time derivative when the initial datum has Hölder regularity of exponent $\theta$.
-- source:
--   Chemotaxis/HigherDim/Existence/HeatEstimates.lean, lines 924-1047, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_df.hex_6b.Def_Chemotaxis_HigherDim_Existence_HeatInterface
import Mathlib

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Topology
open Chemotaxis
open Chemotaxis.HigherDim
open Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : E n → ℝ}

theorem Chemotaxis.HigherDim.Existence.heat_holder_second_estimate
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc 0 1, ∀ f,
      HolderFinite Ω θ (ambient Ω f) →
      c2Norm Ω (ambient Ω (H.op t f)) + ‖H.dt t f‖ ≤
        C * t ^ (-1 + θ / 2) * holderNorm Ω θ (ambient Ω f) := by sorry
