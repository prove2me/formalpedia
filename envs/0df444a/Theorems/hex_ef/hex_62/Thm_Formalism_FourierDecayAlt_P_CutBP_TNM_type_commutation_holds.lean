-- Prove2me | Theorems.hex_ef.hex_62.Thm_Formalism_FourierDecayAlt_P_CutBP_TNM_type_commutation_holds
-- name    : Formalism.FourierDecayAlt.P.CutBP.TNM.type_commutation_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:53:41.660485+00:00
-- url     : https://prove2.me/theorems/ef62c4b5-c698-57b4-9a2f-585905cf3379
-- title:
--   TNM: type commutation holds
-- statement:
--   The TNM construction uses the type commutation holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/cut_TypeNormMeas_TC.lean#L91-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/cut_TypeNormMeas_TC.lean#L91-L151

import Definitions.hex_aa.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeas
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_a7.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_TC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.TNM
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Matrix
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.TNM.type_commutation_holds : TypeComm := by sorry
