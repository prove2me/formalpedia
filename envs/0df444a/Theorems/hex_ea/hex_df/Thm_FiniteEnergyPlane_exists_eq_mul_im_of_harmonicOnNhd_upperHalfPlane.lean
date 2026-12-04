-- Prove2me | Theorems.hex_ea.hex_df.Thm_FiniteEnergyPlane_exists_eq_mul_im_of_harmonicOnNhd_upperHalfPlane
-- name    : FiniteEnergyPlane.exists_eq_mul_im_of_harmonicOnNhd_upperHalfPlane
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T17:57:09.950008+00:00
-- url     : https://prove2.me/theorems/eadfeb01-3e6b-5342-8ff9-d282dbb99e6e
-- title:
--   Harmonic functions on the half-plane with bounded gradient and zero boundary values are multiples of Im z
-- statement:
--   Let $a:\mathbb{C}\to\mathbb{R}$ be $C^1$ on the closed upper half-plane $\{\operatorname{Im} z\ge0\}$ and harmonic on the open upper half-plane, with $a(x)=0$ for all real $x$ and $\|Da(z)\|\le C$ for $\operatorname{Im} z>0$. Then there is $\beta\in\mathbb{R}$ with
--   $$a(z)=\beta\,\operatorname{Im} z\qquad\text{for all } z \text{ with } \operatorname{Im} z\ge 0 .$$
--
--   Role: classification of harmonic functions with bounded gradient on a half-plane under a Dirichlet condition; used for the $\mathbb{R}$-coordinate of pseudoholomorphic half-planes with boundary on a level set.
--
--   **Formalization Note** "$C^1$ on the closed half-plane" is `ContDiffOn ℝ 1 a {z | 0 ≤ z.im}` (derivatives within the closed half-plane); harmonicity is Mathlib's `InnerProductSpace.HarmonicOnNhd a {z | 0 < z.im}`; the gradient bound uses `fderiv` at interior points only.
-- source:
--   Standard complex analysis (Liouville-type theorem for the half-plane)

import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Complex.Basic

namespace FiniteEnergyPlane

open scoped ContDiff

/-- A harmonic function on the upper half-plane with bounded gradient, `C¹` up to the real axis
and vanishing there, is a multiple of `Im z`. Let `a : ℂ → ℝ` be `C¹` on the closed upper
half-plane, harmonic on the open upper half-plane, zero on `ℝ`, with `‖Da(z)‖ ≤ C` for
`Im z > 0`. Then there is `β ∈ ℝ` with `a z = β Im z` for all `z` with `Im z ≥ 0`. -/
theorem exists_eq_mul_im_of_harmonicOnNhd_upperHalfPlane (a : ℂ → ℝ)
    (ha : ContDiffOn ℝ 1 a {z | 0 ≤ z.im})
    (hharm : InnerProductSpace.HarmonicOnNhd a {z | 0 < z.im}) (h0 : ∀ x : ℝ, a x = 0) (C : ℝ)
    (hC : ∀ z : ℂ, 0 < z.im → ‖fderiv ℝ a z‖ ≤ C) :
    ∃ β : ℝ, ∀ z : ℂ, 0 ≤ z.im → a z = β * z.im := by
  sorry

end FiniteEnergyPlane
