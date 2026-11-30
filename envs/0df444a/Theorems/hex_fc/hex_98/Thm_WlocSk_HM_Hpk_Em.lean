-- Prove2me | Theorems.hex_fc.hex_98.Thm_WlocSk_HM_Hpk_Em
-- name    : WlocSk.HM.Hpk_Em
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:40:17.514684+00:00
-- url     : https://prove2.me/theorems/fc9864df-3497-5fc6-9f1b-c5996f62a983
-- title:
--   HM: Hpk Em
-- statement:
--   The HM construction uses the Hpk Em property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NotMidCases.lean#L176-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NotMidCases.lean#L176-L197

import Definitions.hex_a8.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_InstLocallyCompactSpace
import Definitions.hex_4a.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NotMidCases
import Theorems.hex_9f.hex_60.Thm_Formalism_FourierDecayAlt_P_B2x3_Hpk_Em

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Topology
open scoped ComplexConjugate ENNReal NNReal
open WlocSk WlocSk.HM
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}

theorem WlocSk.HM.Hpk_Em : Hpk k r * Em k r = Em k r * Hb k := by sorry
