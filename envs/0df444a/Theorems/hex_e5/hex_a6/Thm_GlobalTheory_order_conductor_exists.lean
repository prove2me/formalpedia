-- Prove2me | Theorems.hex_e5.hex_a6.Thm_GlobalTheory_order_conductor_exists
-- name    : GlobalTheory.order_conductor_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:34:03.55245+00:00
-- url     : https://prove2.me/theorems/e5a6697a-4484-41da-868d-2f3b9a86762d
-- title:
--   Global Theory: order conductor exists
-- statement:
--   The Global Theory construction uses the order conductor exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitPowerInOrder.lean#L6-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitPowerInOrder.lean#L6-L26

import Mathlib
import Definitions.hex_6b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitPowerInOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory

theorem GlobalTheory.order_conductor_exists (K F : Type) [CommRing K] [IsDomain K] [Module.Finite ℤ K]
    [Field F] [NumberField F] [Algebra K F] [IsFractionRing K F] :
    ∃ d : K, d ≠ 0 ∧ ∀ x : 𝓞 F, ∃ y : K, algebraMap K F y = algebraMap K F d * (x : F) := by sorry
