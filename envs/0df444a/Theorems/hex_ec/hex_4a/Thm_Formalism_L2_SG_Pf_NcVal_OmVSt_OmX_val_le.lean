-- Prove2me | Theorems.hex_ec.hex_4a.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_val_le
-- name    : Formalism.L2.SG.Pf.NcVal.OmVSt.OmX.val_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:37:09.547924+00:00
-- url     : https://prove2.me/theorems/ec4aa7df-993b-576c-b1b8-ac714e32bd54
-- title:
--   Om X: val le
-- statement:
--   The Om X construction uses the val le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/OmVSDBwdHolds.lean#L83-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/OmVSDBwdHolds.lean#L83-L90

import Mathlib
import Definitions.hex_70.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OneMemOev
import Definitions.hex_4a.hex_c9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVSDBwdHolds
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.OmVSt Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  NumberField IsDedekindDomain Formalism.L2.SG.Pf.NcVal.OmVSt.OmW
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.Pf.NcVal.OmVSt.OmX.val_le (v : PlX X) (f : X.B.I.F)
    (hf : inclR (F := X.B.I.F) (Fv X.B.I.F v) (algebraMap X.B.I.F X.B.I.E f) ∈ OEv (E := X.B.I.E) v) :
    v.valuation X.B.I.F f ≤ 1 := by sorry
