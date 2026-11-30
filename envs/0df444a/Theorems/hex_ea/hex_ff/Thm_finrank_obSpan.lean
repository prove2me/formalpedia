-- Prove2me | Theorems.hex_ea.hex_ff.Thm_finrank_obSpan
-- name    : finrank_obSpan
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:26:26.479657+00:00
-- url     : https://prove2.me/theorems/eaffd6c8-3636-496e-bcd6-47bc824c9aac
-- title:
--   finrank ob Span: finrank ob Span
-- statement:
--   The finrank ob Span construction uses the finrank ob Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3875-L3880
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3875-L3880

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ} {T : F →ₗ[ℂ] F}
omit [FiniteDimensional ℂ F]

theorem finrank_obSpan {ι : Type*} [Fintype ι] (u : OrthonormalBasis ι ℂ F) (s : Finset ι) :
    finrank ℂ (obSpan u s) = s.card := by sorry
