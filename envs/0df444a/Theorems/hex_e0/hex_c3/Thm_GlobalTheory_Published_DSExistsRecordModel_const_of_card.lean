-- Prove2me | Theorems.hex_e0.hex_c3.Thm_GlobalTheory_Published_DSExistsRecordModel_const_of_card
-- name    : GlobalTheory.Published.DSExistsRecordModel.const_of_card
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:46:01.012532+00:00
-- url     : https://prove2.me/theorems/e0c382b6-598b-550f-8aee-4f1c7ec6147c
-- title:
--   DSExists Record Model: const of card
-- statement:
--   The DSExists Record Model construction uses the const of card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/DsExistsOfDefinite.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/DsExistsOfDefinite.lean#L22-L31

import Mathlib
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_24.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LowestRankThree_f0832d4281715cd2
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone
import Definitions.hex_d0.hex_85.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDefinite_9b8e3915dac6f7ef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta
noncomputable section
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.DSExistsRecordModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.Published.DSExistsRecordModel.const_of_card {n : ℕ} (ε : Fin n → Bool)
    (h : (Finset.univ.filter fun a => ε a = true).card = 0 ∨ (Finset.univ.filter fun a => ε a = false).card = 0) :
    ∃ b, ε = fun _ => b := by sorry
