-- Prove2me | Theorems.hex_e0.hex_7f.Thm_PI_NGStepBBW_qmul_memR
-- name    : PI.NGStepBBW.qmul_memR
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:44:40.295981+00:00
-- url     : https://prove2.me/theorems/e07f1442-c4fb-573e-96b5-4e6929ffe96d
-- title:
--   NGStep BBW: qmul mem R
-- statement:
--   The NGStep BBW construction uses the qmul mem R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/HaarIdx.lean#L112-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/HaarIdx.lean#L112-L121

import Definitions.hex_d5.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_IsOpenLocO
import Definitions.hex_72.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_HaarIdx
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ValuativeRel MeasureTheory
open PI PI.NGStepBBW
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.L2.SG.NGDict
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]

theorem PI.NGStepBBW.qmul_memR {M : Model F E} {g : SplitG M.L} (h : M.split = some g) {x : E} (hx : x ∈ M.L.O) :
    algebraMap F E (g.q : F) * x ∈ M.R := by sorry
