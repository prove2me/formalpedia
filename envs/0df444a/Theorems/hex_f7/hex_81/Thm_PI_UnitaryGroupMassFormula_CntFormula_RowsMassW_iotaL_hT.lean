-- Prove2me | Theorems.hex_f7.hex_81.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_iotaL_hT
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.iotaL_hT
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:05:37.99278+00:00
-- url     : https://prove2.me/theorems/f7816ece-1be7-45f8-b728-1d2f9bef3843
-- title:
--   Rows Mass W: iota L h T
-- statement:
--   The Rows Mass W construction uses the iota L h T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowClassOfSplit.lean#L215-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowClassOfSplit.lean#L215-L224

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabFSymmMemPerp
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T}
variable {f f' : Fin D.R.rS → (VS D).V}

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.iotaL_hT (hf' : IsDualF F0 f') (m m' : WbQ D F0) :
    (VS D).hT (iotaL hf' m) (iotaL hf' m') = hWb D F0 m m' := by sorry
