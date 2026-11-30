-- Prove2me | Theorems.hex_ea.hex_73.Thm_PI_UnitaryGroupMassFormula_GsFr_s_ofReal
-- name    : PI.UnitaryGroupMassFormula.GsFr.s_ofReal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:33:15.151749+00:00
-- url     : https://prove2.me/theorems/ea732cf7-581f-57ae-b061-1fa5bbf1725a
-- title:
--   Gs Fr: s of Real
-- statement:
--   The Gs Fr construction uses the s of Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/SMulVec.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/SMulVec.lean#L33-L34

import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
import Definitions.hex_9b.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_SMulVec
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

theorem PI.UnitaryGroupMassFormula.GsFr.s_ofReal {f : E → ℝ} (hf : Sm f s) : Sm (fun x => ((f x : ℝ) : ℂ)) s := by sorry
