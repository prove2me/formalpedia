-- Prove2me | Theorems.hex_eb.hex_4d.Thm_GlobalTheory_TorsionForm_Odd_dbar_wedge_comm
-- name    : GlobalTheory.TorsionForm.Odd.dbar_wedge_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:36:09.209332+00:00
-- url     : https://prove2.me/theorems/eb4dee3d-827c-4f9c-9311-70a7365e5d5d
-- title:
--   Odd: dbar wedge comm
-- statement:
--   The Odd construction uses the dbar wedge comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnWedgeAnticomm.lean#L83-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnWedgeAnticomm.lean#L83-L86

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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}

theorem GlobalTheory.TorsionForm.Odd.dbar_wedge_comm {m : ℕ} (k : Fin m) {σ : Pt E g → Ext m} {P : Pt E g}
    (hσ : DifferentiableAt ℝ σ P) (v : Pt E g) :
    d01 (fun Q => wedge k (σ Q)) P v = wedge k (d01 σ P v) := by sorry
