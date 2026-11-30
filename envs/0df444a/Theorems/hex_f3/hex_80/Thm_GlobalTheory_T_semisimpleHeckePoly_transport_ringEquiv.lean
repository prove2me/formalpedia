-- Prove2me | Theorems.hex_f3.hex_80.Thm_GlobalTheory_T_semisimpleHeckePoly_transport_ringEquiv
-- name    : GlobalTheory.T.semisimpleHeckePoly_transport_ringEquiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:42:49.582964+00:00
-- url     : https://prove2.me/theorems/f380bd6c-e20e-54b6-8378-31d48b4d8b10
-- title:
--   T: semisimple Hecke Poly transport ring Equiv
-- statement:
--   The T construction uses the semisimple Hecke Poly transport ring Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SemisimpleHeckePolyTransportRingEquivStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SemisimpleHeckePolyTransportRingEquivStatement.lean#L8-L9

import Mathlib
import Definitions.hex_81.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SemisimpleHeckePolyTransportRingEquiv
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_33.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SemisimpleHeckePolyTransportRingEquivStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.semisimpleHeckePoly_transport_ringEquiv : ∀ (N l w : ℕ) {E : Type} [Field E] (ι : E ≃+* ℂ) (lam : Letter → E), SSPotB N l w (fun T => ι (lam T)) → ∃ P ∈ admissibleLettersSubalgebra E N l, FreeAlgebra.lift E lam P = 1 ∧ ∀ F ∈ Pot E w (Gam N l), ∀ T : Letter, admitted N l T → (opL E N l T - lam T • (1 : Module.End E (ℂ → MvPolynomial (Fin 2) E))) (FreeAlgebra.lift E (opL E N l) P F) ∈ Triv E w (Gam N l) := by sorry
