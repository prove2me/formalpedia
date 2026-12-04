-- Prove2me | Theorems.hex_e4.hex_f5.Thm_GlobalTheory_CovDomGrp_eOf_Pc_apply
-- name    : GlobalTheory.CovDomGrp.eOf_Pc_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:15:57.619479+00:00
-- url     : https://prove2.me/theorems/e4f50c97-11aa-5d47-871b-61156d0fa8a7
-- title:
--   Cov Dom Grp: e Of Pc apply
-- statement:
--   The Cov Dom Grp construction uses the e Of Pc apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsometrySubOneOrthogonalLeCoordinates.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsometrySubOneOrthogonalLeCoordinates.lean#L14-L16

import Mathlib
import Definitions.hex_d7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordEquivSymmApply
import Definitions.hex_21.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsometrySubOneOrthogonalLeCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.PoincareInHH.PoincareSetting GlobalTheory.CovDom GlobalTheory.CovDomGrp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CovDomGrp
variable {D : D7} (X : HidaSetting D)

theorem GlobalTheory.CovDomGrp.eOf_Pc_apply (u : D.what₂.Word) (i : Fin (2 * D.R.rS + D.R.k + 1)) (a : Fin D.R.rS) :
    GlobalTheory.SgAlg.eOf (Pc X u) i a = crdH X (X.eX a) i := by sorry
