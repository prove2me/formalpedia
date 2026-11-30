-- Prove2me | Theorems.hex_ef.hex_c6.Thm_quad_upper
-- name    : quad_upper
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:19:11.434134+00:00
-- url     : https://prove2.me/theorems/efc6906c-10d1-56be-9b16-b46d81b9da4a
-- title:
--   quad upper: quad upper
-- statement:
--   The upper quadratic estimate, deduced from `quad_lower` by changing signs.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4388-L4411
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4388-L4411

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ}
omit [FiniteDimensional ℂ F]

theorem quad_upper {T₀ D R : F →L[ℂ] F} (hT₀ : (T₀ : F →ₗ[ℂ] F).IsSymmetric)
    (u : OrthonormalBasis (Fin n) ℂ F) (ν : Fin n → ℝ) (hu1 : ∀ j, T₀ (u j) = (ν j : ℂ) • u j)
    (Z : Finset (Fin n)) {νk dk g h δ : ℝ} (hg : 0 < g) (hh : 0 ≤ h) (hR : ‖R‖ ≤ δ * h)
    (hZν : ∀ j ∈ Z, ν j = νk) (hZoff : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → ⟪u i, D (u j)⟫_ℂ = 0)
    (hZd : ∀ j ∈ Z, RCLike.re ⟪u j, D (u j)⟫_ℂ ≤ dk) (x : F)
    (hx : ∀ j ∉ Z, ⟪u j, x⟫_ℂ ≠ 0 → ν j ≤ νk - g) :
    RCLike.re ⟪x, (T₀ + (h : ℂ) • D + R) x⟫_ℂ ≤
      (νk + h * dk + δ * h + h ^ 2 * (|dk| + 3 * ‖D‖) ^ 2 / (4 * g)) * ‖x‖ ^ 2 := by sorry
