-- Prove2me | Theorems.hex_f5.hex_66.Thm_PolyaBridge_SpectralDiscrete_spectralEigenvalue_tendsto_zero_from_above
-- name    : PolyaBridge.SpectralDiscrete.spectralEigenvalue_tendsto_zero_from_above
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:11.522681+00:00
-- url     : https://prove2.me/theorems/f566d21d-46a7-5b52-a156-df0b365c0e85
-- title:
--   Spectral Discrete: spectral Eigenvalue tendsto zero from above
-- statement:
--   The Spectral Discrete construction uses the spectral Eigenvalue tendsto zero from above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6718-L6724
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6718-L6724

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

theorem PolyaBridge.SpectralDiscrete.spectralEigenvalue_tendsto_zero_from_above :
    Tendsto (CompactSpectral.spectralEigenvalue T) atTop (𝓝[>] (0 : ℝ)) := by sorry
