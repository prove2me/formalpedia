-- Prove2me | Theorems.hex_f7.hex_dd.Thm_PI_UnitaryGroupMassFormula_GsFr_vmv_mulVec
-- name    : PI.UnitaryGroupMassFormula.GsFr.vmv_mulVec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:03:14.575168+00:00
-- url     : https://prove2.me/theorems/f7dde013-5f86-5f51-8131-125d4baf4cac
-- title:
--   Gs Fr: vmv mul Vec
-- statement:
--   The Gs Fr construction uses the vmv mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/XiHermitianCofactorDet.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/XiHermitianCofactorDet.lean#L18-L24

import Definitions.hex_a9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLoc
import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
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
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)

theorem PI.UnitaryGroupMassFormula.GsFr.vmv_mulVec (u v : Fin m → ℂ) :
    vecMulVec u (star u ᵥ* H) *ᵥ v = herm H v u • u := by sorry
