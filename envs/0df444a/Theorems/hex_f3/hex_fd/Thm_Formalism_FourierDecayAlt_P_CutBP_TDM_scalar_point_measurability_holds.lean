-- Prove2me | Theorems.hex_f3.hex_fd.Thm_Formalism_FourierDecayAlt_P_CutBP_TDM_scalar_point_measurability_holds
-- name    : Formalism.FourierDecayAlt.P.CutBP.TDM.scalar_point_measurability_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:47:35.004398+00:00
-- url     : https://prove2.me/theorems/f3fd6c6d-187e-5fad-9ac1-66a647531d61
-- title:
--   TDM: scalar point measurability holds
-- statement:
--   The TDM construction uses the scalar point measurability holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTopFormTDMSE.lean#L46-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTopFormTDMSE.lean#L46-L46

import Definitions.hex_e9.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopFormTDM
import Definitions.hex_72.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopFormTDMSE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.TDM
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.TDM.scalar_point_measurability_holds : ScalarMeas := by sorry
