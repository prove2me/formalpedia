-- Prove2me | Theorems.hex_eb.hex_1c.Thm_GlobalTheory_TorsionForm_Odd_contr_wedge
-- name    : GlobalTheory.TorsionForm.Odd.contr_wedge
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:00:28.42679+00:00
-- url     : https://prove2.me/theorems/eb1c3641-5403-4373-af61-688e4f82d8fe
-- title:
--   Odd: contr wedge
-- statement:
--   The Odd construction uses the contr wedge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnWedgeAnticomm.lean#L48-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnWedgeAnticomm.lean#L48-L57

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

theorem GlobalTheory.TorsionForm.Odd.contr_wedge {m : ℕ} {i k : Fin m} (hik : i ≠ k) (w : Ext m) :
    contr i (wedge k w) = -wedge k (contr i w) := by sorry
