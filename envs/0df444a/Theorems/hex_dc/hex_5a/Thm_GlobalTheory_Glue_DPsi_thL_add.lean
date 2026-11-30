-- Prove2me | Theorems.hex_dc.hex_5a.Thm_GlobalTheory_Glue_DPsi_thL_add
-- name    : GlobalTheory.Glue.DPsi.thL_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:55:34.670267+00:00
-- url     : https://prove2.me/theorems/dc5a8427-4465-4fe8-9a28-755e254328d9
-- title:
--   DPsi: th L add
-- statement:
--   The DPsi construction uses the th L add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmulKaehlerDReparametrizationEq.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmulKaehlerDReparametrizationEq.lean#L13-L15

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_59.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmulKaehlerDReparametrizationEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 GlobalTheory.Glue
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.DPsi
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.Glue.DPsi.thL_add (a b : Lau p) : thL (a + b) = thL a + thL b := by sorry
