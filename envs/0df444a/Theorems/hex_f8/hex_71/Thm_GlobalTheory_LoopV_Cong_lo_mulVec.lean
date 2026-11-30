-- Prove2me | Theorems.hex_f8.hex_71.Thm_GlobalTheory_LoopV_Cong_lo_mulVec
-- name    : GlobalTheory.LoopV.Cong.lo_mulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:40:29.503131+00:00
-- url     : https://prove2.me/theorems/f871062f-8207-54dc-9e76-4e87ca13a650
-- title:
--   Cong: lo mul Vec
-- statement:
--   The Cong construction uses the lo mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CongruenceStabUFromIntegralUnipotentIsometry.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CongruenceStabUFromIntegralUnipotentIsometry.lean#L40-L46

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
variable {K : Type} [Field K] {r : ℕ}

theorem GlobalTheory.LoopV.Cong.lo_mulVec {L : Matrix (Fin (r + 1)) (Fin (r + 1)) K} (h : IsLoUni L) (y : Fin (r + 1) → K)
    (hy : ∀ i : Fin r, y i.castSucc = 0) : L *ᵥ y = y := by sorry
