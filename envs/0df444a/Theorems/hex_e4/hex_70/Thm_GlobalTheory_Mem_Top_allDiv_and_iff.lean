-- Prove2me | Theorems.hex_e4.hex_70.Thm_GlobalTheory_Mem_Top_allDiv_and_iff
-- name    : GlobalTheory.Mem.Top.allDiv_and_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:53:31.377185+00:00
-- url     : https://prove2.me/theorems/e470f964-ac06-5f1f-adb4-ad69118bf088
-- title:
--   Top: all Div and iff
-- statement:
--   The Top construction uses the all Div and iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PointPropertyEqSizeFree.lean#L116-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PointPropertyEqSizeFree.lean#L116-L118

import Mathlib
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_4a.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PointPropertyEqSizeFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField

theorem GlobalTheory.Mem.Top.allDiv_and_iff (Q Q' : ∀ D : D7, Obj2 D → Prop) (D : D7) (Y : Lay D) :
    allDiv (fun D O => Q D O ∧ Q' D O) D Y ↔ allDiv Q D Y ∧ allDiv Q' D Y := by sorry
