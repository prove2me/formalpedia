-- Prove2me | Theorems.hex_e1.hex_86.Thm_PI_IwaMeasEx_Nrm_continuous_embC
-- name    : PI.IwaMeasEx.Nrm.continuous_embC
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:58:54.796165+00:00
-- url     : https://prove2.me/theorems/e1868c09-511e-589b-8501-efac0e7689e4
-- title:
--   Nrm: continuous emb C
-- statement:
--   The Nrm construction uses the continuous emb C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/LeviSizesMeasurable.lean#L64-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/LeviSizesMeasurable.lean#L64-L73

import Definitions.hex_6a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_AlgebraMapIntMemIntAd
import Definitions.hex_f9.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ParabolicDecomposition
import Definitions.hex_f4.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NatSmulMulEq
import Definitions.hex_8e.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_LeviSizesMeasurable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Nrm
open Matrix NumberField Topology Filter MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates Formalism.L2.S.S7.DensDefs
  Formalism.L2.S.S7.WittLeviSubgroups Formalism.L2.S.S7.PositiveOrthantChangeOfVariables Formalism.L2.S.S7.GLOne
open scoped TensorProduct nonZeroDivisors
variable (I : AutInst)
attribute [local instance] AfT.tAf
attribute [local instance] topRing t2
attribute [local instance] mAf
attribute [local instance] borel_mAf

theorem PI.IwaMeasEx.Nrm.continuous_embC {ι : Type} [Fintype ι] (b : Module.Basis ι I.F I.E) :
    Continuous (fun c : ι → Af I.F => (∑ j, b j ⊗ₜ[I.F] c j : AEf I)) := by sorry
