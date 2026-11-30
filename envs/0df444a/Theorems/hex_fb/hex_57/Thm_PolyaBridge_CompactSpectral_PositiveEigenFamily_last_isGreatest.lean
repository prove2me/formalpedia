-- Prove2me | Theorems.hex_fb.hex_57.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_last_isGreatest
-- name    : PolyaBridge.CompactSpectral.PositiveEigenFamily.last_isGreatest
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:07:23.533815+00:00
-- url     : https://prove2.me/theorems/fb57e916-cdf1-5997-8665-b90002d325b1
-- title:
--   Positive Eigen Family: last is Greatest
-- statement:
--   The Positive Eigen Family construction uses the last is Greatest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4698-L4700
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4698-L4700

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
open PolyaBridge.CompactSpectral.PositiveEigenFamily
variable {T : H →L[ℝ] H} {j : ℕ}

theorem PolyaBridge.CompactSpectral.PositiveEigenFamily.last_isGreatest (f : PositiveEigenFamily T j) (hj : 0 < j) :
    IsGreatest (SpectralThreshold T j) (f.values (j - 1)) := by sorry
