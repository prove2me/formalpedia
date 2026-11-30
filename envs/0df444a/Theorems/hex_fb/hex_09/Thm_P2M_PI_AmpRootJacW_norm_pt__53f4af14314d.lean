-- Prove2me | Theorems.hex_fb.hex_09.Thm_P2M_PI_AmpRootJacW_norm_pt__53f4af14314d
-- name    : P2M_PI_AmpRootJacW_norm_pt__53f4af14314d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:48:09.008569+00:00
-- url     : https://prove2.me/theorems/fb097bb1-42d8-5452-bd83-223dab3b12ca
-- title:
--   P2 M PI Amp Root Jac W norm pt  53f4af14314d: P2 M PI Amp Root Jac W norm pt  53f4af14314d
-- statement:
--   The P2 M PI Amp Root Jac W norm pt  53f4af14314d construction uses the P2 M PI Amp Root Jac W norm pt  53f4af14314d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupJacobian/ContinuousRootCoords.lean#L82-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupJacobian/ContinuousRootCoords.lean#L82-L85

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

theorem P2M_PI_AmpRootJacW_norm_pt__53f4af14314d (p : Point ℂ (r + 1)) (i : Fin (r + 1)) :
    ‖ptζ p i‖ = ‖ptEntry p.1 i.val (pv p.1 i.val)‖ := by sorry

alias «PI».«AmpRootJacW».«norm_ptζ» := P2M_PI_AmpRootJacW_norm_pt__53f4af14314d
