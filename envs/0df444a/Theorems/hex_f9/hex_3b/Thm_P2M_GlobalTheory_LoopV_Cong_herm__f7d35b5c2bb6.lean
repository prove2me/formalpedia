-- Prove2me | Theorems.hex_f9.hex_3b.Thm_P2M_GlobalTheory_LoopV_Cong_herm__f7d35b5c2bb6
-- name    : P2M_GlobalTheory_LoopV_Cong_herm__f7d35b5c2bb6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:34:55.759493+00:00
-- url     : https://prove2.me/theorems/f93bdb2e-4124-5caa-b330-d8ead0ddf541
-- title:
--   P2 M Global Theory Loop V Cong herm  f7d35b5c2bb6: P2 M Global Theory Loop V Cong herm  f7d35b5c2bb6
-- statement:
--   The P2 M Global Theory Loop V Cong herm  f7d35b5c2bb6 construction uses the P2 M Global Theory Loop V Cong herm  f7d35b5c2bb6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CongruenceStabUFromIntegralUnipotentIsometry.lean#L138-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CongruenceStabUFromIntegralUnipotentIsometry.lean#L138-L140

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_97.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetFromBlocksSingle
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_7f.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLattice
import Definitions.hex_b3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CongruenceStabUFromIntegralUnipotentIsometry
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
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cong
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem P2M_GlobalTheory_LoopV_Cong_herm__f7d35b5c2bb6 (x y : S.V) : S.hT x y = star (S.hT y x) := by sorry

alias «GlobalTheory».«LoopV».«Cong».«herm'» := P2M_GlobalTheory_LoopV_Cong_herm__f7d35b5c2bb6
