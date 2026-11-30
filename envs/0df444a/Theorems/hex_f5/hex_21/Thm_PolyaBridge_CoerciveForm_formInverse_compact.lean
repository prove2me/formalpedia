-- Prove2me | Theorems.hex_f5.hex_21.Thm_PolyaBridge_CoerciveForm_formInverse_compact
-- name    : PolyaBridge.CoerciveForm.formInverse_compact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:08:14.264108+00:00
-- url     : https://prove2.me/theorems/f5214aa6-ab29-561e-87e1-7996d52e4154
-- title:
--   Coercive Form: form Inverse compact
-- statement:
--   The Coercive Form construction uses the form Inverse compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5164-L5167
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5164-L5167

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

theorem PolyaBridge.CoerciveForm.formInverse_compact (J : V →L[ℝ] H) (hJcompact : IsCompactOperator J)
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B) :
    IsCompactOperator (formInverse J B hB) := by sorry
