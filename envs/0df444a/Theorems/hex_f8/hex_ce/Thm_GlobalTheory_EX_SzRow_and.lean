-- Prove2me | Theorems.hex_f8.hex_ce.Thm_GlobalTheory_EX_SzRow_and
-- name    : GlobalTheory.EX.SzRow.and
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T08:41:45.235965+00:00
-- url     : https://prove2.me/theorems/f8ceb4af-16ae-46b4-85b7-173c80e24b79
-- title:
--   Sz Row: and
-- statement:
--   The Sz Row construction uses the and property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowAndImp.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SzRowAndImp.lean#L9-L22

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_d5.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowAndImp
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX

theorem GlobalTheory.EX.SzRow.and {P Q : FC → ∀ D : D7, SizeData₂ D → Prop} (hP : SzRow P) (hQ : SzRow Q) :
    SzRow (fun C D L => P C D L ∧ Q C D L) := by sorry
