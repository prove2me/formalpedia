-- Prove2me | Theorems.hex_ec.hex_43.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_nilpotent_lie_finite_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.nilpotent_lie_finite_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:52:24.63695+00:00
-- url     : https://prove2.me/theorems/ec436218-66b1-535b-bc69-25da8fae9b7a
-- title:
--   Smooth Transfer Regularity: nilpotent lie finite holds
-- statement:
--   The Smooth Transfer Regularity construction uses the nilpotent lie finite holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NilpotentLieFiniteHolds.lean#L10-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NilpotentLieFiniteHolds.lean#L10-L34

import Definitions.hex_38.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartEqsOfParts
import Definitions.hex_8f.hex_c1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFixesTailCoords
import Definitions.hex_e0.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NilpotentLieFiniteHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.nilpotent_lie_finite_holds : LieNFin := by sorry
