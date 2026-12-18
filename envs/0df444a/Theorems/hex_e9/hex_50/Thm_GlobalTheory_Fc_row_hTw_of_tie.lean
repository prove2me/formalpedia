-- Prove2me | Theorems.hex_e9.hex_50.Thm_GlobalTheory_Fc_row_hTw_of_tie
-- name    : GlobalTheory.Fc.row_hTw_of_tie
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:41:14.029091+00:00
-- url     : https://prove2.me/theorems/e9504044-b79b-5e39-88e9-bc5f511c2ab2
-- title:
--   Fc: row h Tw of tie
-- statement:
--   The Fc construction uses the row h Tw of tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RowHTwOfTie.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RowHTwOfTie.lean#L10-L15

import Mathlib
import Definitions.hex_09.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_CountsIrreducibilityConstants
import Definitions.hex_ff.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapBaseTiedSel
import Definitions.hex_9a.hex_4c.Def_Formalism_LocalToGlobal_TieTwRecOf
import Definitions.hex_47.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowHTwOfTie
import Theorems.hex_0c.hex_45.Thm_Formalism_MainNotions_G_ExtremalProjector_R1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem.Top GlobalTheory.Fc
open GlobalTheory GlobalTheory.Fc

theorem GlobalTheory.Fc.row_hTw_of_tie : ∀ (Q : V4.Slot) (Lk : LkT Bundle), Row Q Lk (AtAll HasTie) → R1.TwistConditionAtBundlePoints Q Lk := by sorry
