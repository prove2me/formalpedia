-- Prove2me | Theorems.hex_e8.hex_93.Thm_commute_arcForm
-- name    : commute_arcForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:55.015166+00:00
-- url     : https://prove2.me/theorems/e8938ccd-8443-565e-bfcc-fcaad65eb2dd
-- title:
--   commute arc Form: commute arc Form
-- statement:
--   The commute arc Form construction uses the commute arc Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8579-L8585
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8579-L8585

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem commute_arcForm {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) (c : ℝ) :
    U * arcForm U c = arcForm U c * U := by sorry
