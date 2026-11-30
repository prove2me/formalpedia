-- Prove2me | Theorems.hex_fa.hex_96.Thm_GlobalTheory_SplitColim_exists_stage_rep
-- name    : GlobalTheory.SplitColim.exists_stage_rep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:10:44.769327+00:00
-- url     : https://prove2.me/theorems/fa96f683-c2a8-50c3-b807-74718dbdeaa0
-- title:
--   Split Colim: exists stage rep
-- statement:
--   The Split Colim construction uses the exists stage rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLateSplitOfFilteredColimit.lean#L42-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLateSplitOfFilteredColimit.lean#L42-L57

import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_27.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyFiniteBaseChangeFilteredColimitStatement
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLateSplitOfFilteredColimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitColim
variable {J : Type} [SmallCategory J] [IsFiltered J] {F : J ⥤ CommRingCat.{0}} {c : Cocone F}

theorem GlobalTheory.SplitColim.exists_stage_rep (hc : IsColimit c) (k₁ : J) {ι : Type} [Finite ι] (t : ι → c.pt) :
    ∃ (K : J) (h : k₁ ⟶ K) (u : ι → F.obj K), ∀ i, (c.ι.app K).hom (u i) = t i := by sorry
