-- Prove2me | Theorems.hex_f1.hex_fc.Thm_PI_AprimeInfW_jacOneGood
-- name    : PI.AprimeInfW.jacOneGood
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:51:22.467304+00:00
-- url     : https://prove2.me/theorems/f1fcfb93-5a1d-5b2d-9f5c-f6f1976a260e
-- title:
--   Aprime Inf W: jac One Good
-- statement:
--   The Aprime Inf W construction uses the jac One Good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/JacGlue.lean#L185-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/JacGlue.lean#L185-L186

import Mathlib
import Definitions.hex_81.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_JacCut
import Definitions.hex_ce.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ImgLim
import Definitions.hex_07.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_FibInv
import Definitions.hex_90.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_T2SpaceTensorProductFiniteExtension
import Definitions.hex_7a.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_JacGlue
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
open MeasureTheory Topology Filter Metric Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct

theorem PI.AprimeInfW.jacOneGood (hK : KPos) : JacOneFor GoodP := by sorry
