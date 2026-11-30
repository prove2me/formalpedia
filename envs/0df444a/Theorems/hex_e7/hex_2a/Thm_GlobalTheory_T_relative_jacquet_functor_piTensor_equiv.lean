-- Prove2me | Theorems.hex_e7.hex_2a.Thm_GlobalTheory_T_relative_jacquet_functor_piTensor_equiv
-- name    : GlobalTheory.T.relative_jacquet_functor_piTensor_equiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:26:32.471142+00:00
-- url     : https://prove2.me/theorems/e72a8138-f23d-5bb3-8dd4-79904b140dbe
-- title:
--   T: relative jacquet functor pi Tensor equiv
-- statement:
--   The T construction uses the relative jacquet functor pi Tensor equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelativeJacquetFunctorPiTensorEquivStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelativeJacquetFunctorPiTensorEquivStatement.lean#L9-L10

import Mathlib
import Definitions.hex_bf.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelativeJacquetFunctorPiTensorEquiv
import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_e2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmRep
import Definitions.hex_23.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelativeJacquetFunctorPiTensorEquivStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.relative_jacquet_functor_piTensor_equiv : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (α β : Type) [Fintype α] [Fintype β] [LinearOrder β] (m : α → Type) [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (c : α → β → Type) [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)] (f : ∀ i, (Σ j, c i j) ≃ m i) (X : α → Type) [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)] (ρ : ∀ i, Representation ℂ (GL (m i) k) (X i)), Nonempty ((GlobalTheory.SmGL.relJac f (GlobalTheory.SmGL.piTensor ρ)).Equiv (GlobalTheory.SmGL.piTensor fun i => GlobalTheory.SmGL.jac (f i) (ρ i))) := by sorry
