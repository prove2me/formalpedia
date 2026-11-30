-- Prove2me | Theorems.hex_e5.hex_90.Thm_GlobalTheory_ringOfIntegers_action_injective
-- name    : GlobalTheory.ringOfIntegers_action_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:16:21.278111+00:00
-- url     : https://prove2.me/theorems/e5909ff8-ea8b-47e1-9a73-f143b855612d
-- title:
--   Global Theory: ring Of Integers action injective
-- statement:
--   The Global Theory construction uses the ring Of Integers action injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEqZeroOfDualKilledByTensor.lean#L6-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEqZeroOfDualKilledByTensor.lean#L6-L25

import Mathlib
import Definitions.hex_73.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqZeroOfDualKilledByTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial
open GlobalTheory

theorem GlobalTheory.ringOfIntegers_action_injective (F : Type) [Field F] [NumberField F] (X : Type)
    [AddCommGroup X] [Module.Free ℤ X] [Nontrivial X] (ρ : 𝓞 F →+* Module.End ℤ X) :
    Function.Injective ρ := by sorry
