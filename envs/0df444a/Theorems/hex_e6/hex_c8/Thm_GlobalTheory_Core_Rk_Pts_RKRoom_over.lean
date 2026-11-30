-- Prove2me | Theorems.hex_e6.hex_c8.Thm_GlobalTheory_Core_Rk_Pts_RKRoom_over
-- name    : GlobalTheory.Core.Rk.Pts.RKRoom.over
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:36:52.184279+00:00
-- url     : https://prove2.me/theorems/e6c89ddc-1a8d-420d-aed1-3f7f71e55526
-- title:
--   RKRoom: over
-- statement:
--   The RKRoom construction uses the over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/RealisedChainTorusEq.lean#L194-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/RealisedChainTorusEq.lean#L194-L197

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions
open GlobalTheory.Core.Rk.Pts
variable (F : Pts)
variable {F}

theorem GlobalTheory.Core.Rk.Pts.RKRoom.over {ε : ℝ} {Tr : ℝ → D7 → Prop} (h : F.RKRoom ε) (hT : F.Within Tr) : F.RKRoomOver Tr ε := by sorry
