-- Prove2me | Theorems.hex_dd.hex_dc.Thm_GlobalTheory_LevelSplit_comp_comm
-- name    : GlobalTheory.LevelSplit.comp_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:20:12.34666+00:00
-- url     : https://prove2.me/theorems/dddc1dbf-8c70-5330-b13e-bcef71fb8589
-- title:
--   Level Split: comp comm
-- statement:
--   The Level Split construction uses the comp comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelSubgroupOpenNeighbourhood.lean#L32-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelSubgroupOpenNeighbourhood.lean#L32-L42

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_5d.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelSubgroupOpenNeighbourhood
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelSplit
open scoped Matrix
open GlobalTheory.WeilM
variable {R : Type} [CommRing R] {B : Type} [Ring B] [Algebra R B]

theorem GlobalTheory.LevelSplit.comp_comm {e : R} (he : e * e = e) (X Y : B) (hY : e • (Y - 1) = Y - 1) :
    ((1 - e) • (X - 1) + 1) * Y = Y * ((1 - e) • (X - 1) + 1) := by sorry
