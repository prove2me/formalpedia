-- Prove2me | Theorems.hex_fc.hex_0e.Thm_PolyaBridge_SpectralDiscrete_eigenvalue_iff_indexed
-- name    : PolyaBridge.SpectralDiscrete.eigenvalue_iff_indexed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:20.351778+00:00
-- url     : https://prove2.me/theorems/fc0e282e-3c18-56c1-bb0b-45625fd18955
-- title:
--   Spectral Discrete: eigenvalue iff indexed
-- statement:
--   The Spectral Discrete construction uses the eigenvalue iff indexed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6774-L6788
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6774-L6788

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.SpectralDiscrete
open Set Filter
open scoped InnerProductSpace Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {T : H →L[ℝ] H}
  (hCompact : IsCompactOperator T)
  (hSymmetric : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
  (hPositive : ∀ x : H, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ)
  (hInfinite : ¬ Module.Finite ℝ H)
include hCompact hSymmetric hPositive hInfinite

theorem PolyaBridge.SpectralDiscrete.eigenvalue_iff_indexed {μ : ℝ} (hμ : 0 < μ) :
    (∃ x : H, x ≠ 0 ∧ T x = μ • x) ↔
      ∃ j : ℕ, 0 < j ∧ CompactSpectral.spectralEigenvalue T j = μ := by sorry
