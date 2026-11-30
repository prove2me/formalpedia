-- Prove2me | Theorems.hex_ed.hex_98.Thm_GlobalTheory_TorsionForm_sgn_erase_of_mem_ne
-- name    : GlobalTheory.TorsionForm.sgn_erase_of_mem_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:47:12.07389+00:00
-- url     : https://prove2.me/theorems/ed981bc1-d974-41a0-8f1c-5bce8d73bd5b
-- title:
--   Torsion Form: sgn erase of mem ne
-- statement:
--   The Torsion Form construction uses the sgn erase of mem ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SgnInsertOfNotMemNe.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SgnInsertOfNotMemNe.lean#L16-L22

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

theorem GlobalTheory.TorsionForm.sgn_erase_of_mem_ne {m : ℕ} (i : Fin m) {k : Fin m} {S : Finset (Fin m)} (hk : k ∈ S) :
    sgn i (S.erase k) = sgn i S * (if k < i then -1 else 1) := by sorry
