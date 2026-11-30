-- Prove2me | Theorems.hex_f0.hex_8b.Thm_MassDataMassesW_KCptW_isCompact_Ohat
-- name    : MassDataMassesW.KCptW.isCompact_Ohat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:00:24.118811+00:00
-- url     : https://prove2.me/theorems/f08b9c5e-87d8-40b8-8a61-c13951dac9cf
-- title:
--   KCpt W: is Compact Ohat
-- statement:
--   The KCpt W construction uses the is Compact Ohat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/IsCompactOhat.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/IsCompactOhat.lean#L25-L32

import Definitions.hex_17.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_LatHat
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_3d.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_IsCompactOhat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataMassesW MassDataMassesW.KCptW
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures MeasureTheory NumberField IsDedekindDomain
  Topology PI.AdicCompletionValuation MassDataLevelSSteps.LatTop MassDataLevelSSteps Matrix
variable (F : Type) [Field F] [NumberField F]

theorem MassDataMassesW.KCptW.isCompact_Ohat : IsCompact (Ohat F) := by sorry
