-- Prove2me | Theorems.hex_e4.hex_f8.Thm_Formalism_FourierDecayAlt_P_CutMP_modelPlaceBuilt2_of_rotK
-- name    : Formalism.FourierDecayAlt.P.CutMP.modelPlaceBuilt2_of_rotK
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T23:28:27.660981+00:00
-- url     : https://prove2.me/theorems/e4f89b26-c0c6-5625-ba7a-fd3b0896bb78
-- title:
--   Cut MP: model Place Built2 of rot K
-- statement:
--   The Cut MP construction uses the model Place Built2 of rot K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreDone.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreDone.lean#L43-L45

import Definitions.hex_55.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotCut
import Definitions.hex_69.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRMove
import Definitions.hex_e3.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRConst
import Definitions.hex_11.hex_3d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvFinal
import Definitions.hex_38.hex_ef.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRTopAct
import Definitions.hex_f7.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRInt
import Definitions.hex_e8.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRTrans
import Definitions.hex_cf.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnReal
import Definitions.hex_6c.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCRefCut
import Definitions.hex_b7.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvTr
import Definitions.hex_84.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCRefAn
import Definitions.hex_05.hex_3c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCHolRest
import Definitions.hex_b8.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCLocal
import Definitions.hex_b9.hex_17.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnAnn
import Definitions.hex_62.hex_78.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnFinal
import Definitions.hex_48.hex_56.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGenTransferCut
import Definitions.hex_22.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGenTransferFn
import Definitions.hex_a2.hex_a4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTKLine
import Definitions.hex_3f.hex_21.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GTSS
import Definitions.hex_17.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCFinal
import Definitions.hex_ea.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddDone
import Definitions.hex_eb.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreDone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP

theorem Formalism.FourierDecayAlt.P.CutMP.modelPlaceBuilt2_of_rotK (hJ : JfSmoothDS) (hR : Gauge.GC.GTRRotK) (h : JA.SSn.SSnRep) :
    Formalism.FourierDecayAlt.JCT.ModelPlaceBuilt2 := by sorry
