-- Prove2me | Theorems.hex_dc.hex_97.Thm_PolyaBridge_CoerciveForm_eigenvector_iff_weak_equation
-- name    : PolyaBridge.CoerciveForm.eigenvector_iff_weak_equation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:03:54.929041+00:00
-- url     : https://prove2.me/theorems/dc9716e7-9b44-5346-929d-ec8c9220d836
-- title:
--   Coercive Form: eigenvector iff weak equation
-- statement:
--   Operator eigenvectors are precisely solutions of the weak eigen-equation.
--   This statement uses the actual form `B`, including when `V` has the H¹ norm.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5221-L5228
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5221-L5228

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
open PolyaBridge PolyaBridge.CoerciveForm
open scoped InnerProductSpace
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem PolyaBridge.CoerciveForm.eigenvector_iff_weak_equation (J : V →L[ℝ] H) (hJdense : DenseRange J)
    (hJinj : Function.Injective J) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : IsCoercive B) (u : V) (lam : ℝ) :
    (∃ hu : J u ∈ (associatedOperator J B hB).domain,
      associatedOperator J B hB ⟨J u, hu⟩ = lam • J u) ↔
      ∀ v : V, B u v = lam * ⟪J u, J v⟫_ℝ := by sorry
