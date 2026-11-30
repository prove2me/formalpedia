-- Prove2me | Theorems.hex_fa.hex_21.Thm_GlobalTheory_CommDet_drop_self
-- name    : GlobalTheory.CommDet.drop_self
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:46:00.589796+00:00
-- url     : https://prove2.me/theorems/fa21aea7-d5d6-47eb-a2ad-eceabb5539b2
-- title:
--   Comm Det: drop self
-- statement:
--   The Comm Det construction uses the drop self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsStableGraphOfEqualAnnihilators.lean#L122-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsStableGraphOfEqualAnnihilators.lean#L122-L126

import Mathlib
import Definitions.hex_f6.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsStableGraphOfEqualAnnihilators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.CommDet
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type}

theorem GlobalTheory.CommDet.drop_self (C : ι → Subalgebra ℂ (Module.End ℂ V)) (v : ι) {d : Module.End ℂ V}
    (hd : d ∈ drop C v v) : ∃ r : ℂ, algebraMap ℂ (Module.End ℂ V) r = d := by sorry
