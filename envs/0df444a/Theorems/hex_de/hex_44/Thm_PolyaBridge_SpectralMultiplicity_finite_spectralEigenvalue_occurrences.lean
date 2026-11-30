-- Prove2me | Theorems.hex_de.hex_44.Thm_PolyaBridge_SpectralMultiplicity_finite_spectralEigenvalue_occurrences
-- name    : PolyaBridge.SpectralMultiplicity.finite_spectralEigenvalue_occurrences
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:43:10.32332+00:00
-- url     : https://prove2.me/theorems/de44ebf2-72bc-5853-9d78-72c10ceb5c03
-- title:
--   Spectral Multiplicity: finite spectral Eigenvalue occurrences
-- statement:
--   The Spectral Multiplicity construction uses the finite spectral Eigenvalue occurrences property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8007-L8014
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8007-L8014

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

theorem PolyaBridge.SpectralMultiplicity.finite_spectralEigenvalue_occurrences {μ : ℝ} (hμ : 0 < μ) :
    Set.Finite {j : ℕ | 0 < j ∧ CompactSpectral.spectralEigenvalue T j = μ} := by sorry
