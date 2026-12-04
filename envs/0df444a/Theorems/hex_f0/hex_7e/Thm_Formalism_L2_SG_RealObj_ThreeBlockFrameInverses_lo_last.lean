-- Prove2me | Theorems.hex_f0.hex_7e.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_lo_last
-- name    : Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.lo_last
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:06:28.21825+00:00
-- url     : https://prove2.me/theorems/f07e7b52-feda-5b08-a9c6-5119f595ac09
-- title:
--   Three Block Frame Inverses: lo last
-- statement:
--   The Three Block Frame Inverses construction uses the lo last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LeftInverseThreeBlocks.lean#L165-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LeftInverseThreeBlocks.lean#L165-L172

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

theorem Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.lo_last (hP : Formalism.MainNotions.S.IsLoUni P) (i : Fin (r + 1)) :
    P i (Fin.last r) = if i = Fin.last r then 1 else 0 := by sorry
