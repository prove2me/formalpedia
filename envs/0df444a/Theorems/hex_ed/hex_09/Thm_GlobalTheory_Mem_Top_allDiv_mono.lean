-- Prove2me | Theorems.hex_ed.hex_09.Thm_GlobalTheory_Mem_Top_allDiv_mono
-- name    : GlobalTheory.Mem.Top.allDiv_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:53:32.63324+00:00
-- url     : https://prove2.me/theorems/ed091617-4584-5b32-8f48-1fd04b0bcad4
-- title:
--   Top: all Div mono
-- statement:
--   The Top construction uses the all Div mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PointPropertyEqSizeFree.lean#L120-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PointPropertyEqSizeFree.lean#L120-L121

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

theorem GlobalTheory.Mem.Top.allDiv_mono {Q Q' : ∀ D : D7, Obj2 D → Prop} (hQ : ∀ D O, Q D O → Q' D O) {D : D7} {Y : Lay D} (H : allDiv Q D Y) :
    allDiv Q' D Y := by sorry
