-- Prove2me | Theorems.hex_ed.hex_08.Thm_PolyaBridge_SpectralMultiplicity_spectralEigenvalue_multiplicity_eq_finrank
-- name    : PolyaBridge.SpectralMultiplicity.spectralEigenvalue_multiplicity_eq_finrank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:29.453998+00:00
-- url     : https://prove2.me/theorems/ed08fa27-219c-5752-9b1b-473c803ea972
-- title:
--   Spectral Multiplicity: spectral Eigenvalue multiplicity eq finrank
-- statement:
--   Spectral numbering counts each positive eigenvalue exactly as many times as
--   the real dimension of its eigenspace.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8018-L8069
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8018-L8069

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
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open PolyaBridge PolyaBridge.SpectralMultiplicity
open Set Filter
open scoped InnerProductSpace Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {T : H →L[ℝ] H}
  (hCompact : IsCompactOperator T)
  (hSymmetric : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
  (hPositive : ∀ x : H, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ)
  (hInfinite : ¬ Module.Finite ℝ H)
include hCompact hSymmetric hPositive hInfinite

theorem PolyaBridge.SpectralMultiplicity.spectralEigenvalue_multiplicity_eq_finrank {μ : ℝ} (hμ : 0 < μ) :
    Set.ncard {j : ℕ | 0 < j ∧ CompactSpectral.spectralEigenvalue T j = μ} =
      Module.finrank ℝ (Module.End.eigenspace T.toLinearMap μ) := by sorry
