-- Prove2me | Theorems.hex_e1.hex_10.Thm_GlobalTheory_TraceCasimir_trL_apply
-- name    : GlobalTheory.TraceCasimir.trL_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:14:30.148154+00:00
-- url     : https://prove2.me/theorems/e110f4d9-58fd-42a3-8830-1b83f6d3f61e
-- title:
--   Trace Casimir: tr L apply
-- statement:
--   The Trace Casimir construction uses the tr L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparabilityElementOfTraceNondegenerate.lean#L11-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparabilityElementOfTraceNondegenerate.lean#L11-L11

import Mathlib
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparabilityElementOfTraceNondegenerate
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
open GlobalTheory GlobalTheory.TraceCasimir
variable {A : Type} [Ring A] [Module.Free ℤ A] [Module.Finite ℤ A]

theorem GlobalTheory.TraceCasimir.trL_apply (z : A) : trL z = LinearMap.trace ℤ A (LinearMap.mulLeft ℤ z) := by sorry
