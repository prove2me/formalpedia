-- Prove2me | Theorems.hex_e1.hex_b0.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_sitesCommonSpace_v0_eq_Vp
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem.sitesCommonSpace_v0_eq_Vp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:57:00.450185+00:00
-- url     : https://prove2.me/theorems/e1b0cfc1-c761-5bbb-a15a-438c236cfa9c
-- title:
--   VLem: sites Common Space v0 eq Vp
-- statement:
--   The VLem construction uses the sites Common Space v0 eq Vp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGaugeGVTr.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGaugeGVTr.lean#L21-L23

import Definitions.hex_eb.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeVLem
import Definitions.hex_a1.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGVTr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
open Formalism.FourierDecayAlt.P.CutMP.Gauge
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem.sitesCommonSpace_v0_eq_Vp (P : M.Par) (Y : ℂ) : Wd.v0 (MA.sites P (MA.DQ P)) Y = fun b => Vp P Y P.r b 0 := by sorry
