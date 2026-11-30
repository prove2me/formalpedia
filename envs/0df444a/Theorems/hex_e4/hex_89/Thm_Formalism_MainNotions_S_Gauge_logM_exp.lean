-- Prove2me | Theorems.hex_e4.hex_89.Thm_Formalism_MainNotions_S_Gauge_logM_exp
-- name    : Formalism.MainNotions.S.Gauge.logM_exp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:44:33.003489+00:00
-- url     : https://prove2.me/theorems/e489d564-efcb-5b5c-8f7a-cd09c67911ef
-- title:
--   Gauge: log M exp
-- statement:
--   The Gauge construction uses the log M exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensL.lean#L59-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensL.lean#L59-L59

import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
import Definitions.hex_fb.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
open scoped Matrix.Norms.Operator

theorem Formalism.MainNotions.S.Gauge.logM_exp {X : MxC n} (hX : X ∈ (eX n).source) : logM n (NormedSpace.exp X) = X := by sorry
