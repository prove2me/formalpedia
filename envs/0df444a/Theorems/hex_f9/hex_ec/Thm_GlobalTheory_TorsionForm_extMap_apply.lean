-- Prove2me | Theorems.hex_f9.hex_ec.Thm_GlobalTheory_TorsionForm_extMap_apply
-- name    : GlobalTheory.TorsionForm.extMap_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:49:41.477705+00:00
-- url     : https://prove2.me/theorems/f9ec6d03-c4bf-4d5a-a7ab-2ce52aa99286
-- title:
--   Torsion Form: ext Map apply
-- statement:
--   The Torsion Form construction uses the ext Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapApply.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapApply.lean#L22-L23

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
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
open Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm

theorem GlobalTheory.TorsionForm.extMap_apply {m : ℕ} (φ : Matrix (Fin m) (Fin m) ℂ) (w : Ext m) :
    extMap φ w = ∑ S, w S • genProd φ S := by sorry
