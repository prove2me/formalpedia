-- Prove2me | Theorems.hex_ee.hex_fe.Thm_DirichletBridge_spectralDirichletEigenvalue_eq_inverse
-- name    : DirichletBridge.spectralDirichletEigenvalue_eq_inverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:01:52.440288+00:00
-- url     : https://prove2.me/theorems/eefe5689-c180-50ca-961b-aaaccdf06d42
-- title:
--   Dirichlet Bridge: spectral Dirichlet Eigenvalue eq inverse
-- statement:
--   The Dirichlet Bridge construction uses the spectral Dirichlet Eigenvalue eq inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6469-L6473
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6469-L6473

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
open DirichletBridge
open MeasureTheory Set Real
open scoped InnerProductSpace

theorem DirichletBridge.spectralDirichletEigenvalue_eq_inverse (Ω : Set ℂ)
    (hbdd : Bornology.IsBounded Ω) {j : ℕ} (hj : 1 ≤ j) :
    spectralDirichletEigenvalue Ω hbdd j =
      (PolyaBridge.CompactSpectral.spectralEigenvalue (dirichletResolventZero Ω hbdd) j)⁻¹ := by sorry
