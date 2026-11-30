-- Prove2me | Theorems.hex_e2.hex_97.Thm_GlobalTheory_TorsionForm_Odd_wedge_neg
-- name    : GlobalTheory.TorsionForm.Odd.wedge_neg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:00:08.718923+00:00
-- url     : https://prove2.me/theorems/e2975e61-0044-49d6-a20f-c35d74f9204c
-- title:
--   Odd: wedge neg
-- statement:
--   The Odd construction uses the wedge neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnWedgeAnticomm.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnWedgeAnticomm.lean#L59-L60

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_d6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnWedgeAnticomm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Odd

theorem GlobalTheory.TorsionForm.Odd.wedge_neg {m : ℕ} (i : Fin m) (w : Ext m) : wedge i (-w) = -wedge i w := by sorry
