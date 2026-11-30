-- Prove2me | Theorems.hex_e1.hex_24.Thm_PolyaBridge_CoerciveForm_riesz_solution
-- name    : PolyaBridge.CoerciveForm.riesz_solution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:08:07.342137+00:00
-- url     : https://prove2.me/theorems/e1249fd6-d388-524d-ae8b-670c28bb1282
-- title:
--   Coercive Form: riesz solution
-- statement:
--   The Coercive Form construction uses the riesz solution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5015-L5019
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5015-L5019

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

theorem PolyaBridge.CoerciveForm.riesz_solution (J : V →L[ℝ] H) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : IsCoercive B) (f : H) :
    hB.continuousLinearEquivOfBilin (solution J B hB f) =
      ContinuousLinearMap.adjoint J f := by sorry
