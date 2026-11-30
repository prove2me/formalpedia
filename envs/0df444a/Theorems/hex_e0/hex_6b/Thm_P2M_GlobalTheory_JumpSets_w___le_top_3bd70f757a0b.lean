-- Prove2me | Theorems.hex_e0.hex_6b.Thm_P2M_GlobalTheory_JumpSets_w___le_top_3bd70f757a0b
-- name    : P2M_GlobalTheory_JumpSets_w___le_top_3bd70f757a0b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:14:52.41663+00:00
-- url     : https://prove2.me/theorems/e06b28f9-d479-4578-8d6d-5f804f0e27fd
-- title:
--   P2 M Global Theory Jump Sets w   le top 3bd70f757a0b: P2 M Global Theory Jump Sets w   le top 3bd70f757a0b
-- statement:
--   The P2 M Global Theory Jump Sets w   le top 3bd70f757a0b construction uses the P2 M Global Theory Jump Sets w   le top 3bd70f757a0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L118-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L118-L128

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ
variable {D : D7}

theorem P2M_GlobalTheory_JumpSets_w___le_top_3bd70f757a0b (L : SizeData₂ D) : L.sc.w'' D.R.n ≤ L.sc.b' + L.sc.b' / L.sc.x := by sorry

alias «GlobalTheory».«JumpSets».«w''_le_top» := P2M_GlobalTheory_JumpSets_w___le_top_3bd70f757a0b
