-- Prove2me | Theorems.hex_f2.hex_72.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_gCore_of_genTransfer
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gCore_of_genTransfer
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:05:39.490857+00:00
-- url     : https://prove2.me/theorems/f272da66-b154-55aa-b676-1423389f249f
-- title:
--   GC: g Core of gen Transfer
-- statement:
--   The GC construction uses the g Core of gen Transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCFinal.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCFinal.lean#L13-L15

import Definitions.hex_49.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCAsm
import Definitions.hex_d1.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCModelLocal
import Definitions.hex_90.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCRadSpSmooth
import Definitions.hex_1b.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCGenToQQ
import Definitions.hex_25.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCFamLocal
import Definitions.hex_b3.hex_ad.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCSecMove
import Definitions.hex_24.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheSectionStab
import Definitions.hex_7a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGQLFam
import Definitions.hex_63.hex_5c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGRawSmooth
import Definitions.hex_17.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gCore_of_genTransfer (hGT : GenTransfer) : GCore := by sorry
