-- Prove2me | Theorems.hex_f4.hex_0a.Thm_Formalism_FourierDecayAlt_P_CutMP_capaVpM_zero
-- name    : Formalism.FourierDecayAlt.P.CutMP.capaVpM_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:52:30.623429+00:00
-- url     : https://prove2.me/theorems/f40a41d1-b4bc-5a65-b869-320444a5543c
-- title:
--   Cut MP: capa Vp M zero
-- statement:
--   The Cut MP construction uses the capa Vp M zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapAVTr.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapAVTr.lean#L20-L21

import Definitions.hex_a8.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapA
import Definitions.hex_be.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRModelV
import Definitions.hex_b1.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRDrTr
import Definitions.hex_e4.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAVTr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Gauge Gauge.VLem
noncomputable section
variable (P : M.Par) (L : R.LevelData (MA.A P (MA.DQ P)) P.r)

theorem Formalism.FourierDecayAlt.P.CutMP.capaVpM_zero (Y : ℂ) : capaVpM P L Y 0 = 1 := by sorry
