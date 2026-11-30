-- Prove2me | Theorems.hex_ef.hex_9e.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_orthonormal
-- name    : PolyaBridge.CompactSpectral.PositiveEigenFamily.orthonormal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:01:49.746701+00:00
-- url     : https://prove2.me/theorems/ef9e98e7-8194-5220-a935-5945f5d42e93
-- title:
--   Positive Eigen Family: orthonormal
-- statement:
--   The Positive Eigen Family construction uses the orthonormal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4541-L4546
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4541-L4546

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
variable {T : H →L[ℝ] H} {n : ℕ}

theorem PolyaBridge.CompactSpectral.PositiveEigenFamily.orthonormal (f : PositiveEigenFamily T n) :
    Orthonormal ℝ (fun i : Fin n => f.vectors i) := by sorry
