-- Prove2me | Theorems.hex_f5.hex_ee.Thm_PI_AprimeInfW_isOpen_ne_zero_top
-- name    : PI.AprimeInfW.isOpen_ne_zero_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:58:09.83098+00:00
-- url     : https://prove2.me/theorems/f5eef860-85a2-555c-8815-e34812d59670
-- title:
--   Aprime Inf W: is Open ne zero top
-- statement:
--   The Aprime Inf W construction uses the is Open ne zero top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PolarLocalOfAction.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PolarLocalOfAction.lean#L30-L31

import Mathlib
import Definitions.hex_f1.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SqChartCore
import Definitions.hex_74.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PolarLocalOfAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Filter Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct

theorem PI.AprimeInfW.isOpen_ne_zero_top : IsOpen (({0}ᶜ ∩ {⊤}ᶜ : Set ENNReal)) := by sorry
