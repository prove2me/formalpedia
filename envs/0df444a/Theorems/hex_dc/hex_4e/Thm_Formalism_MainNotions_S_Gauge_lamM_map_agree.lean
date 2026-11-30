-- Prove2me | Theorems.hex_dc.hex_4e.Thm_Formalism_MainNotions_S_Gauge_lamM_map_agree
-- name    : Formalism.MainNotions.S.Gauge.lamM_map_agree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:37:43.578332+00:00
-- url     : https://prove2.me/theorems/dc4ef863-6399-595e-a293-617a7c44ccf6
-- title:
--   Gauge: lam M map agree
-- statement:
--   The Gauge construction uses the lam M map agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensG.lean#L24-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensG.lean#L24-L51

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

theorem Formalism.MainNotions.S.Gauge.lamM_map_agree {s : ℝ} (hL : LocInv ε s) (x y : Formalism.REAL.UJ ε) {B : Set (Formalism.REAL.UJ ε)} (hB : MeasurableSet B)
    (hBx : B ⊆ (fun h => x * h) '' (expC ε '' Metric.ball 0 s)) (hBy : B ⊆ (fun h => y * h) '' (expC ε '' Metric.ball 0 s)) :
    (lamM ε s).map (fun h => x * h) B = (lamM ε s).map (fun h => y * h) B := by sorry
