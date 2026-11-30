-- Prove2me | Theorems.hex_f5.hex_18.Thm_PolyaBridge_CompactSpectral_exists_positive_eigenfamily
-- name    : PolyaBridge.CompactSpectral.exists_positive_eigenfamily
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:01:17.650126+00:00
-- url     : https://prove2.me/theorems/f51873db-ddaa-5682-b735-976c0bd8f556
-- title:
--   Compact Spectral: exists positive eigenfamily
-- statement:
--   Strict positivity and infinite dimension rule out the stopping alternative in
--   `exists_eigen_family`. Consequently every finite truncation exists.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4567-L4588
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4567-L4588

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.CompactSpectral
open Set
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem PolyaBridge.CompactSpectral.exists_positive_eigenfamily {T : H →L[ℝ] H}
    (hCompact : IsCompactOperator T)
    (hSymmetric : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hPositive : ∀ x : H, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ)
    (hInfinite : ¬ Module.Finite ℝ H) (n : ℕ) :
    Nonempty (PositiveEigenFamily T n) := by sorry
