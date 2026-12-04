-- Prove2me | Theorems.hex_f3.hex_77.Thm_GlobalTheory_CovDomGrp_hT_vecOf
-- name    : GlobalTheory.CovDomGrp.hT_vecOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:15:37.026705+00:00
-- url     : https://prove2.me/theorems/f3775145-7d59-5757-941e-95246aa6f5e2
-- title:
--   Cov Dom Grp: h T vec Of
-- statement:
--   The Cov Dom Grp construction uses the h T vec Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CoordEquivSymmApply.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CoordEquivSymmApply.lean#L46-L54

import Mathlib
import Definitions.hex_2e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Direct
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_7c.hex_92.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibRat
import Definitions.hex_d7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordEquivSymmApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.PoincareInHH.PoincareSetting GlobalTheory.CovDom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CovDomGrp
variable {D : D7} (X : HidaSetting D)

theorem GlobalTheory.CovDomGrp.hT_vecOf (a b : Fin (2 * D.R.rS + D.R.k + 1) → D.host.E) :
    (VS D).hT (vecOf X a) (vecOf X b) = GlobalTheory.SgAlg.form (D.sp.cm.sig : D.host.E →+* D.host.E) (Jc X) b a := by sorry
