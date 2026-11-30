-- Prove2me | Theorems.hex_fd.hex_04.Thm_Formalism_MainNotions_S_Gauge_continuous_matrixEntryAbsSum
-- name    : Formalism.MainNotions.S.Gauge.continuous_matrixEntryAbsSum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:38:45.641339+00:00
-- url     : https://prove2.me/theorems/fd040635-1b49-58a5-ab4a-6952bd27d132
-- title:
--   Gauge: continuous matrix Entry Abs Sum
-- statement:
--   The Gauge construction uses the continuous matrix Entry Abs Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfL.lean#L144-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfL.lean#L144-L146

import Definitions.hex_fb.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensPf
import Definitions.hex_2b.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfB
import Definitions.hex_30.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set Function
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}

theorem Formalism.MainNotions.S.Gauge.continuous_matrixEntryAbsSum (ε : Fin n → Bool) : Continuous (fun t : EL ε => ∑ i, ∑ j, ‖linT ε t i j‖) := by sorry
