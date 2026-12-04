-- Prove2me | Theorems.hex_de.hex_e2.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RadTA_sum_crd
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RadTA.sum_crd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:33:54.89701+00:00
-- url     : https://prove2.me/theorems/dee211b5-0283-59c7-af71-cc4b37f8999a
-- title:
--   Rad TA: sum crd
-- statement:
--   The Rad TA construction uses the sum crd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCLRadTAsmA.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCLRadTAsmA.lean#L29-L32

import Definitions.hex_fb.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCLRadTCut
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_d8.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedF
import Definitions.hex_3b.hex_2f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCLRadTAsmA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RadTA
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RadTA.sum_crd (v : ℂ) : ∑ t : Fin 2, crd t v • e2 t = v := by sorry
