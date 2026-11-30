-- Prove2me | Theorems.hex_e6.hex_ea.Thm_GlobalTheory_TorsionForm_sgn_insert_of_notMem_ne
-- name    : GlobalTheory.TorsionForm.sgn_insert_of_notMem_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:00:35.052395+00:00
-- url     : https://prove2.me/theorems/e6eaf714-695f-4a36-ba77-796fff48ebba
-- title:
--   Torsion Form: sgn insert of not Mem ne
-- statement:
--   The Torsion Form construction uses the sgn insert of not Mem ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SgnInsertOfNotMemNe.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SgnInsertOfNotMemNe.lean#L8-L14

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SgnInsertOfNotMemNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm

theorem GlobalTheory.TorsionForm.sgn_insert_of_notMem_ne {m : ℕ} {i : Fin m} (k : Fin m) {S : Finset (Fin m)} (hi : i ∉ S) :
    sgn k (insert i S) = sgn k S * (if i < k then -1 else 1) := by sorry
