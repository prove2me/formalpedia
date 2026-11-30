-- Prove2me | Theorems.hex_f4.hex_4a.Thm_PI_AmpRootJacW_measurableSet_RStab
-- name    : PI.AmpRootJacW.measurableSet_RStab
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:47:54.177136+00:00
-- url     : https://prove2.me/theorems/f44a9bc4-878d-5e66-b7f0-005917103dab
-- title:
--   Amp Root Jac W: measurable Set RStab
-- statement:
--   The Amp Root Jac W construction uses the measurable Set RStab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupJacobian/ContinuousRootCoords.lean#L255-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupJacobian/ContinuousRootCoords.lean#L255-L260

import Definitions.hex_11.hex_fd.Def_Formalism_PeriodIntegrals_AmpRoot
import Definitions.hex_89.hex_9e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_SUpPowEqZero
import Definitions.hex_55.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_BlkLt
import Definitions.hex_f2.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_ContinuousRootCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
open PI PI.AmpRootJacW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}

theorem PI.AmpRootJacW.measurableSet_RStab (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    MeasurableSet {x : Mt k r | Matrix.of x ∈ RStab k r g} := by sorry
