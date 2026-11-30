-- Prove2me | Theorems.hex_fa.hex_23.Thm_GlobalTheory_ringOfIntegers_trace_mulLeft_nondegenerate
-- name    : GlobalTheory.ringOfIntegers_trace_mulLeft_nondegenerate
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:36:57.168429+00:00
-- url     : https://prove2.me/theorems/fa23a7c9-ed78-576c-9250-99407b9c59e6
-- title:
--   Global Theory: ring Of Integers trace mul Left nondegenerate
-- statement:
--   The Global Theory construction uses the ring Of Integers trace mul Left nondegenerate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingOfIntegersTraceMulLeftNondegenerate.lean#L7-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingOfIntegersTraceMulLeftNondegenerate.lean#L7-L35

import Mathlib
import Definitions.hex_69.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingOfIntegersTraceMulLeftNondegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.ringOfIntegers_trace_mulLeft_nondegenerate :
    ∀ (K : Type) [Field K] [NumberField K] (x : 𝓞 K),
      (∀ y : 𝓞 K, LinearMap.trace ℤ (𝓞 K) (LinearMap.mulLeft ℤ (x * y)) = 0) → x = 0 := by sorry
