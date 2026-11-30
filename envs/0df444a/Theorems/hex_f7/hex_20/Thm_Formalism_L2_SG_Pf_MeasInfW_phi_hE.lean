-- Prove2me | Theorems.hex_f7.hex_20.Thm_Formalism_L2_SG_Pf_MeasInfW_phi_hE
-- name    : Formalism.L2.SG.Pf.MeasInfW.phi_hE
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:46:33.842716+00:00
-- url     : https://prove2.me/theorems/f7208b5c-ef66-5062-a243-af5f302409b2
-- title:
--   Meas Inf W: phi h E
-- statement:
--   The Meas Inf W construction uses the phi h E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteMeasureTransfer/ConjSubMulVec.lean#L121-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteMeasureTransfer/ConjSubMulVec.lean#L121-L125

import Mathlib
import Definitions.hex_bc.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_MeasureIsomorphismAtInfinity
import Definitions.hex_95.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_ConjSubMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.L2.SG.AdBridge
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.S (AutInst uMat)
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MeasInfW
variable (I : AutInst)

theorem Formalism.L2.SG.Pf.MeasInfW.phi_hE (v : InfinitePlace I.F) (x y : Fin I.n → I.E) :
    I.φ v (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.hE I.cm.sig I.J x y) = Bv I v (phV I v x) (phV I v y) := by sorry
