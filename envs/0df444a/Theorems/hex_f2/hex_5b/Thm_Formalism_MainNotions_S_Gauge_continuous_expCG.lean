-- Prove2me | Theorems.hex_f2.hex_5b.Thm_Formalism_MainNotions_S_Gauge_continuous_expCG
-- name    : Formalism.MainNotions.S.Gauge.continuous_expCG
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:30:42.323233+00:00
-- url     : https://prove2.me/theorems/f25bab07-d6f8-5f7e-870b-eb0f3aa89fdf
-- title:
--   Gauge: continuous exp CG
-- statement:
--   The Gauge construction uses the continuous exp CG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensG.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensG.lean#L16-L17

import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
import Definitions.hex_90.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensG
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
variable {ε : Fin n → Bool}

theorem Formalism.MainNotions.S.Gauge.continuous_expCG (ε : Fin n → Bool) : Continuous (expC ε) := by sorry
