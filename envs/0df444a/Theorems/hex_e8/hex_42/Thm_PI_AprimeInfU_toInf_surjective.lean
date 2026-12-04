-- Prove2me | Theorems.hex_e8.hex_42.Thm_PI_AprimeInfU_toInf_surjective
-- name    : PI.AprimeInfU.toInf_surjective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:15:35.681294+00:00
-- url     : https://prove2.me/theorems/e842f8ea-a4da-5a6c-94ff-7a80c51d4f5a
-- title:
--   Aprime Inf U: to Inf surjective
-- statement:
--   The Aprime Inf U construction uses the to Inf surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/EqOneOfToHAFin.lean#L163-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/EqOneOfToHAFin.lean#L163-L174

import Mathlib
import Definitions.hex_99.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_WittNr
import Definitions.hex_68.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ContinuousSplitA
import Definitions.hex_9a.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SplitG
import Definitions.hex_d2.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_EqOneOfToHAFin
import Theorems.hex_00.hex_df.Thm_Formalism_UG_Final_SplitIso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Set
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.SG.TypedSets
open scoped TensorProduct
open PI PI.AprimeInfU
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)

theorem PI.AprimeInfU.toInf_surjective (hS : MassDataMassesW.SplitIso) : Function.Surjective (X.toInf hb) := by sorry
