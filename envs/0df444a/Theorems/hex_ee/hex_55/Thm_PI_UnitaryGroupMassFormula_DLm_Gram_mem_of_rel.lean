-- Prove2me | Theorems.hex_ee.hex_55.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_mem_of_rel
-- name    : PI.UnitaryGroupMassFormula.DLm.Gram.mem_of_rel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:56:04.681492+00:00
-- url     : https://prove2.me/theorems/ee556659-bb2d-50a6-9b57-84aee453cb13
-- title:
--   Gram: mem of rel
-- statement:
--   The Gram construction uses the mem of rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/GfEqOfZhat.lean#L45-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/GfEqOfZhat.lean#L45-L76

import Definitions.hex_b7.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFdGramCut
import Definitions.hex_29.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_UnipotentHaarConjInvariant
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_9b.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_GfEqOfZhat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ}

theorem PI.UnitaryGroupMassFormula.DLm.Gram.mem_of_rel (hz : C2.StdZ k r z) (hz' : C2.StdZ k r z') {a b : B.Mat k r} (h : Rel z z' a b) :
    ∃ x ∈ C2.N0set k r z, ∃ y ∈ C2.N0set k r z', b = x * a * y := by sorry
