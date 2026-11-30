-- Prove2me | Theorems.hex_f3.hex_f7.Thm_PolyaBridge_SpectralDiscrete_spectralThreshold_card_bound
-- name    : PolyaBridge.SpectralDiscrete.spectralThreshold_card_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:09:42.463567+00:00
-- url     : https://prove2.me/theorems/f3f7e99a-ffb0-5475-8e66-c5dcc0a3fbd0
-- title:
--   Spectral Discrete: spectral Threshold card bound
-- statement:
--   Compactness bounds the number of orthonormal eigenvectors above any positive threshold.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6638-L6659
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6638-L6659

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

theorem PolyaBridge.SpectralDiscrete.spectralThreshold_card_bound {T : H →L[ℝ] H}
    (hCompact : IsCompactOperator T) {s : ℝ} (hs : 0 < s) :
    ∃ N : ℕ, ∀ j : ℕ, s ∈ CompactSpectral.SpectralThreshold T j → j ≤ N := by sorry
