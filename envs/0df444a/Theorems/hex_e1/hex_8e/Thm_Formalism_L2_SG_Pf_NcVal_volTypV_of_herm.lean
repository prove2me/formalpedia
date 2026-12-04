-- Prove2me | Theorems.hex_e1.hex_8e.Thm_Formalism_L2_SG_Pf_NcVal_volTypV_of_herm
-- name    : Formalism.L2.SG.Pf.NcVal.volTypV_of_herm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:08:37.149256+00:00
-- url     : https://prove2.me/theorems/e18e6929-4f38-5a2a-a583-a235f9a0680f
-- title:
--   Nc Val: vol Typ V of herm
-- statement:
--   The Nc Val construction uses the vol Typ V of herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/VolUFinal.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/VolUFinal.lean#L19-L21

import Mathlib
import Definitions.hex_9d.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_CondAllPf
import Definitions.hex_89.hex_cf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUTF
import Definitions.hex_05.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUHerm
import Definitions.hex_01.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ)

theorem Formalism.L2.SG.Pf.NcVal.volTypV_of_herm (hH : VolUHerm X ψ) : VolTypV X u u' ψ := by sorry
