-- Prove2me | Theorems.hex_f5.hex_5d.Thm_FiniteEnergyPlane_exists_fderiv_ne_zero_notMem_submodule_of_not_subset
-- name    : FiniteEnergyPlane.exists_fderiv_ne_zero_notMem_submodule_of_not_subset
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T15:58:32.193878+00:00
-- url     : https://prove2.me/theorems/f55db184-83a1-5173-85c2-1820573935c9
-- title:
--   Regular points off a totally real subspace near a value of a disk map not defined on the whole disk
-- statement:
--   Let $F$ be a finite-dimensional real normed space, $L\subset F$ a linear subspace, and $J:F\to\operatorname{End}(F)$ such that for $y\in L$ and $v\in L$, $J(y)v\in L$ implies $v=0$. Let $U\subset\mathbb{C}$ be open with $D\not\subset U$, where $D$ is the closed unit disk and $\mathring D$ the open one. Let $u$ be $C^1$ on $U\cap D$ with
--   $$\partial_t u=J(u)\,\partial_s u\quad\text{on }U\cap\mathring D .$$
--   Let $x\in u(U\cap D)$ with $(U\cap D)\cap u^{-1}(x)$ compact, and let $\eta>0$. Then there is $z\in U\cap\mathring D$ with
--   $$\|u(z)-x\|<\eta,\qquad Du(z)\ne0,\qquad u(z)\notin L .$$
--
--   Role: produces interior regular points off a totally real boundary condition near any value of a pseudoholomorphic disk map whose domain is not the whole disk; used to start monotonicity arguments at the boundary.
--
--   **Formalization Note** $C^1$ on $U\cap D$ is `ContDiffOn ℝ 1 u (U ∩ closedBall 0 1)`; the equation uses `fderiv ℝ u z Complex.I` and `fderiv ℝ u z 1`. No condition on the boundary values of $u$ is assumed.
-- source:
--   Elementary

import Mathlib

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Regular points off a totally real subspace near a value of a disk map. Let `F` be a
finite-dimensional real normed space, `L ⊆ F` a linear subspace, and `J : F → (F →L F)` such that
for `y ∈ L` and `v ∈ L`, `J(y) v ∈ L` only if `v = 0`. Let `U ⊆ ℂ` be open, not containing the whole
closed unit disk `D`, and let `u` be `C¹` on `U ∩ D` with `∂ₜu = J(u) ∂ₛu` on `U ∩ D°`. Let `x` be a
value of `u` on `U ∩ D` whose fiber `(U ∩ D) ∩ u⁻¹{x}` is compact, and let `η > 0`. Then there is
`z ∈ U ∩ D°` with `‖u z - x‖ < η`, `Du(z) ≠ 0` and `u z ∉ L`. -/
theorem exists_fderiv_ne_zero_notMem_submodule_of_not_subset {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (J : F → F →L[ℝ] F) (L : Submodule ℝ F)
    (htr : ∀ y ∈ L, ∀ v ∈ L, J y v ∈ L → v = 0) {U : Set ℂ} (hU : IsOpen U)
    (hD : ¬ closedBall (0 : ℂ) 1 ⊆ U) {u : ℂ → F} (hu : ContDiffOn ℝ 1 u (U ∩ closedBall 0 1))
    (hhol : ∀ z ∈ U ∩ ball 0 1, fderiv ℝ u z Complex.I = J (u z) (fderiv ℝ u z 1))
    {x : F} (hx : x ∈ u '' (U ∩ closedBall 0 1))
    (hfib : IsCompact (U ∩ closedBall 0 1 ∩ u ⁻¹' {x})) {η : ℝ} (hη : 0 < η) :
    ∃ z ∈ U ∩ ball 0 1, ‖u z - x‖ < η ∧ fderiv ℝ u z ≠ 0 ∧ u z ∉ L := by
  sorry

end FiniteEnergyPlane
