-- Prove2me | Theorems.hex_f8.hex_1c.Thm_exists_unit_orthogonal
-- name    : exists_unit_orthogonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:17:51.979866+00:00
-- url     : https://prove2.me/theorems/f81c1f6a-17f0-5a95-a3d5-10113e7d2f2a
-- title:
--   exists unit orthogonal: exists unit orthogonal
-- statement:
--   In a subspace of dimension `> n` there is a unit vector orthogonal to `n` given vectors.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L965-L980
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L965-L980

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]

theorem exists_unit_orthogonal {V : Submodule ℂ E} [FiniteDimensional ℂ V] {n : ℕ}
    (hV : n < Module.finrank ℂ V) (v : Fin n → E) :
    ∃ z ∈ V, ‖z‖ = 1 ∧ ∀ i, ⟪v i, z⟫_ℂ = 0 := by sorry
