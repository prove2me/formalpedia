-- Prove2me | Theorems.hex_dc.hex_65.Thm_PI_UnitaryGroupMassFormula_GsFr_Pm_mulVec
-- name    : PI.UnitaryGroupMassFormula.GsFr.Pm_mulVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:17:28.594082+00:00
-- url     : https://prove2.me/theorems/dc653316-094d-4485-b225-f997a09905e2
-- title:
--   Gs Fr: Pm mul Vec
-- statement:
--   The Gs Fr construction uses the Pm mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/PhiMulVec.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/PhiMulVec.lean#L39-L43

import Definitions.hex_c4.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_LocBCore
import Definitions.hex_86.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_PhiMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}

theorem PI.UnitaryGroupMassFormula.GsFr.Pm_mulVec (z v : Fin (2 * r + k + 1) → ℂ) : Pm k r z *ᵥ v = prW k r z v := by sorry
