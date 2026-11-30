-- Prove2me | Theorems.hex_e2.hex_14.Thm_PolyaBridge_CompactSpectral_inverseSpectralEigenvalue_le_of_index_le
-- name    : PolyaBridge.CompactSpectral.inverseSpectralEigenvalue_le_of_index_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:29:15.66113+00:00
-- url     : https://prove2.me/theorems/e214fc66-259c-5fd1-8841-1f11eec51062
-- title:
--   Compact Spectral: inverse Spectral Eigenvalue le of index le
-- statement:
--   The Compact Spectral construction uses the inverse Spectral Eigenvalue le of index le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4791-L4800
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4791-L4800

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

theorem PolyaBridge.CompactSpectral.inverseSpectralEigenvalue_le_of_index_le {T : H →L[ℝ] H}
    (hCompact : IsCompactOperator T)
    (hSymmetric : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hPositive : ∀ x : H, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ)
    (hInfinite : ¬ Module.Finite ℝ H) {j k : ℕ} (hj : 0 < j) (hjk : j ≤ k) :
    inverseSpectralEigenvalue T j ≤ inverseSpectralEigenvalue T k := by sorry
