-- Prove2me | Theorems.hex_f9.hex_aa.Thm_PI_UnitaryGroupMassFormula_CntFormula_DetGa_det_Ga
-- name    : PI.UnitaryGroupMassFormula.CntFormula.DetGa.det_Ga
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:28:13.614085+00:00
-- url     : https://prove2.me/theorems/f9aaa6be-2717-5f17-98a0-bf645c2180a4
-- title:
--   Det Ga: det Ga
-- statement:
--   The Det Ga construction uses the det Ga property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/GoodRDet.lean#L124-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/GoodRDet.lean#L124-L130

import Mathlib
import Definitions.hex_4c.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GzNeOfTotPos
import Definitions.hex_5a.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodRDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.DetGa
open Matrix
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.DetGa.det_Ga (D : Formalism.BasicNotions.D7) (T T' : D.host.E) (Z : MatZ D) :
    (Ga T T' Z).det = ((Equiv.Perm.sign (Equiv.sumComm (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1))) : ℤ) : D.host.E) *
      GZ T T' Z := by sorry
