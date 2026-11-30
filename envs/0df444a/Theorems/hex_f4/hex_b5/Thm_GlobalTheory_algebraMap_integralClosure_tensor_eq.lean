-- Prove2me | Theorems.hex_f4.hex_b5.Thm_GlobalTheory_algebraMap_integralClosure_tensor_eq
-- name    : GlobalTheory.algebraMap_integralClosure_tensor_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:19:24.144873+00:00
-- url     : https://prove2.me/theorems/f4b5abba-ebe1-50fc-9359-1b8552985ae2
-- title:
--   Global Theory: algebra Map integral Closure tensor eq
-- statement:
--   The Global Theory construction uses the algebra Map integral Closure tensor eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapIntegralClosureTensorEq.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapIntegralClosureTensorEq.lean#L28-L31

import Mathlib
import Definitions.hex_29.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocHomAlgebraMap
import Definitions.hex_a2.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapIntegralClosureTensorEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory

theorem GlobalTheory.algebraMap_integralClosure_tensor_eq (S L D : Type) [CommRing S] [Field L]
    [Algebra S L] [CommRing D] [Algebra S D] :
    algebraMap (integralClosure S L) (integralClosure D (TensorProduct S D L)) =
      GlobalTheory.AbhyankarLocal.toNorm S L D := by sorry
