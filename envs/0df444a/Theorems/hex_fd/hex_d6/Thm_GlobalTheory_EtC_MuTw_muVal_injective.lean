-- Prove2me | Theorems.hex_fd.hex_d6.Thm_GlobalTheory_EtC_MuTw_muVal_injective
-- name    : GlobalTheory.EtC.MuTw.muVal_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T14:05:04.833267+00:00
-- url     : https://prove2.me/theorems/fdd6545a-95ee-566a-aa91-1ddcafe207f4
-- title:
--   Mu Tw: mu Val injective
-- statement:
--   The Mu Tw construction uses the mu Val injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MuValInjective.lean#L164-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MuValInjective.lean#L164-L165

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_0c.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveMultiplicativeGroupSectionsUnits
import Definitions.hex_54.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuValInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.MuTw
variable (q : ℕ) [NeZero q]

theorem GlobalTheory.EtC.MuTw.muVal_injective (U : Scheme.{0}) : Function.Injective (muVal q (U := U)) := by sorry
