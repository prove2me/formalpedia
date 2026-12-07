-- Prove2me | Theorems.hex_e7.hex_3d.Thm_FiniteEnergyPlane_contDiffAt_mobius_family
-- name    : FiniteEnergyPlane.contDiffAt_mobius_family
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T17:50:20.195572+00:00
-- url     : https://prove2.me/theorems/e73d1d10-33db-5791-9cd6-0b2e10441f06
-- title:
--   Smoothness of the three-parameter family of disk automorphisms
-- statement:
--   For $p=(p_0,p_1,p_2)\in\mathbb{R}^3$ put $a(p)=p_0+ip_1$ and
--   $$\Phi(p,z)=e^{ip_2}\,\frac{z-a(p)}{1-\overline{a(p)}\,z}.$$
--   For every $n\in\mathbb{N}\cup\{\infty,\omega\}$ and every $(p,z)\in\mathbb{R}^3\times\mathbb{C}$ with $\max_i|p_i|\le\tfrac12$ and $|z|\le 1$, the map $\Phi$ is of class $C^n$ (over $\mathbb{R}$, jointly in $(p,z)$) in a neighbourhood of $(p,z)$.
--
--   Role: the joint regularity of the automorphisms of the unit disk near the identity, as a function of the parameter and the point, on a neighbourhood of a compact set of parameters times the closed disk.
--
--   **Formalization Note** $\mathbb{R}^3$ is `Fin 3 → ℝ` with its sup norm; the statement is `ContDiffAt ℝ n` of the uncurried map at `x : (Fin 3 → ℝ) × ℂ` with `‖x.1‖ ≤ 1 / 2`, `‖x.2‖ ≤ 1`, for `n : WithTop ℕ∞`.
-- source:
--   Standard

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- The three-parameter family of disk automorphisms `(p, z) ↦ e^{i p₂} (z - a) / (1 - ā z)` with `a = p₀ + i p₁` is jointly `Cⁿ` near every point `(p, z)` with `‖p‖ ≤ 1/2` (sup norm) and `‖z‖ ≤ 1`. -/
theorem contDiffAt_mobius_family (n : WithTop ℕ∞) (x : (Fin 3 → ℝ) × ℂ)
    (hx1 : ‖x.1‖ ≤ 1 / 2) (hx2 : ‖x.2‖ ≤ 1) :
    ContDiffAt ℝ n (fun x : (Fin 3 → ℝ) × ℂ =>
      Complex.exp ((x.1 2 : ℂ) * Complex.I) *
        ((x.2 - ((x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I)) /
          (1 - (starRingEnd ℂ) ((x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I) * x.2))) x := by
  sorry

end FiniteEnergyPlane
