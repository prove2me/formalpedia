-- Prove2me | Theorems.hex_e4.hex_bf.Thm_GlobalTheory_LoopC_SizeQ_one_le_size
-- name    : GlobalTheory.LoopC.SizeQ.one_le_size
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:39:10.136451+00:00
-- url     : https://prove2.me/theorems/e4bf9d13-c5b7-5552-bcc0-7d9ce92be749
-- title:
--   Size Q: one le size
-- statement:
--   The Size Q construction uses the one le size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ClassNumberRootDiscFactorLeHHZ.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ClassNumberRootDiscFactorLeHHZ.lean#L13-L18

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_90.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassNumberRootDiscFactorLeHHZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.SizeQ

theorem GlobalTheory.LoopC.SizeQ.one_le_size (D : D7) (b C : ℝ) (Z : GramM D) : 1 ≤ sizeZ D b C Z := by sorry
