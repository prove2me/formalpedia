-- Prove2me | Theorems.hex_df.hex_c7.Thm_GlobalTheory_Mem_DivModel_exists_divStage
-- name    : GlobalTheory.Mem.DivModel.exists_divStage
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:50:32.183875+00:00
-- url     : https://prove2.me/theorems/dfc71d2d-382e-5ad1-ac0f-766f9b09583b
-- title:
--   Div Model: exists div Stage
-- statement:
--   The Div Model construction uses the exists div Stage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsDivStage.lean#L334-L381
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsDivStage.lean#L334-L381

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_8c.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsDivStage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivModel
open Formalism.BasicNotions NumberField IsDedekindDomain TensorProduct

theorem GlobalTheory.Mem.DivModel.exists_divStage (B : Base) (C : Cols B) (W : RowsRest B C) :
    ∃ V : DivStage B C W, V.div.AllGood ∧
      ∀ u, (V.div.Nu u).L = ((C.fm u).lat 0).L.comap ((V.nuIn u).restrictScalars (𝓞 B.LL)) := by sorry
