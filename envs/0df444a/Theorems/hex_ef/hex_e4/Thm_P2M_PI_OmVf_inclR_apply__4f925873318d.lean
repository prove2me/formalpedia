-- Prove2me | Theorems.hex_ef.hex_e4.Thm_P2M_PI_OmVf_inclR_apply__4f925873318d
-- name    : P2M_PI_OmVf_inclR_apply__4f925873318d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:43:09.659491+00:00
-- url     : https://prove2.me/theorems/efe45305-6b87-5cc3-8544-7bed36564284
-- title:
--   P2 M PI Om Vf incl R apply  4f925873318d: P2 M PI Om Vf incl R apply  4f925873318d
-- statement:
--   The P2 M PI Om Vf incl R apply  4f925873318d construction uses the P2 M PI Om Vf incl R apply  4f925873318d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/ExtPHolds.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/ExtPHolds.lean#L30-L34

import Mathlib
import Definitions.hex_4f.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_IsoWGen
import Definitions.hex_53.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_BordMulSM
import Definitions.hex_40.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_LeftInvResHolds
import Definitions.hex_83.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_HRSmulERight
import Definitions.hex_85.hex_49.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_AriEta
import Definitions.hex_db.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_ExtPHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmVf
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain PI.OmLocU PI.OmVd
open Formalism.L2.SG.Pf.NcVal.OmVSt Formalism.L2.SG.Pf.NcVal.OmVSt.OmW Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.TypedSets
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ)

theorem P2M_PI_OmVf_inclR_apply__4f925873318d (v : PlX X) :
    inclR (F := X.B.I.F) (Fv X.B.I.F v) (cD X u' (zi (D := D))) =
      sc (E := X.B.I.E) v (-((Tw u' : ℕ) : Fv X.B.I.F v)) := by sorry

alias «PI».«OmVf».«inclR_apply'» := P2M_PI_OmVf_inclR_apply__4f925873318d
