-- Prove2me | Theorems.hex_f1.hex_49.Thm_Formalism_MainNotions_S_Gauge_expC_cM_logM
-- name    : Formalism.MainNotions.S.Gauge.expC_cM_logM
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:37:31.956078+00:00
-- url     : https://prove2.me/theorems/f1496916-e474-5911-a40e-f2c5fb93fb9f
-- title:
--   Gauge: exp C c M log M
-- statement:
--   The Gauge construction uses the exp C c M log M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensL.lean#L133-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensL.lean#L133-L137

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

theorem Formalism.MainNotions.S.Gauge.expC_cM_logM {ε : Fin n → Bool} {g : Formalism.REAL.UJ ε} (hg : uMat g ∈ tOne ε) :
    expC ε (cM ε (logM n (uMat g))) = g := by sorry
