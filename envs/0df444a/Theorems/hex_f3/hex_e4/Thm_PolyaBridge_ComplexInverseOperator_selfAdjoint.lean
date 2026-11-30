-- Prove2me | Theorems.hex_f3.hex_e4.Thm_PolyaBridge_ComplexInverseOperator_selfAdjoint
-- name    : PolyaBridge.ComplexInverseOperator.selfAdjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:12:13.979897+00:00
-- url     : https://prove2.me/theorems/f3e445f1-b950-5f57-8018-35f20048bac3
-- title:
--   Complex Inverse Operator: self Adjoint
-- statement:
--   The Complex Inverse Operator construction uses the self Adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8169-L8186
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8169-L8186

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
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.ComplexInverseOperator
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem PolyaBridge.ComplexInverseOperator.selfAdjoint (K : H →L[ℂ] H) (hKinj : Function.Injective K)
    (hKsym : K.IsSymmetric) (hKdense : DenseRange K) : IsSelfAdjoint (operator K) := by sorry
