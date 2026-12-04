-- Prove2me | Theorems.hex_f5.hex_b3.Thm_Formalism_FourierDecayAlt_P_CutMP_jDCapA_of_grp
-- name    : Formalism.FourierDecayAlt.P.CutMP.jDCapA_of_grp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:16:30.814192+00:00
-- url     : https://prove2.me/theorems/f5b3e8f6-1cdb-5291-88f7-568552b67d85
-- title:
--   Cut MP: j DCap A of grp
-- statement:
--   The Cut MP construction uses the j DCap A of grp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapAVTr.lean#L189-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapAVTr.lean#L189-L189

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

theorem Formalism.FourierDecayAlt.P.CutMP.jDCapA_of_grp (hG : JDAGrp) : JDCapA := by sorry
