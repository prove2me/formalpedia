-- Prove2me | Theorems.hex_fa.hex_53.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_Pl_mul_PT
-- name    : Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.Pl_mul_PT
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:06:20.028118+00:00
-- url     : https://prove2.me/theorems/fa530340-ea50-5877-a9ba-69686f4c1ce6
-- title:
--   Three Block Frame Inverses: Pl mul PT
-- statement:
--   The Three Block Frame Inverses construction uses the Pl mul PT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LeftInverseThreeBlocks.lean#L186-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LeftInverseThreeBlocks.lean#L186-L200

import Mathlib
import Definitions.hex_2e.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RootCoordinateFrames
import Definitions.hex_fd.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LeftInverseThreeBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.ThreeBlockFrameInverses
variable {r : ℕ}
variable {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}

theorem Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.Pl_mul_PT (hP : Formalism.MainNotions.S.IsLoUni P) : Pl r * Pᵀ = Pl r := by sorry
