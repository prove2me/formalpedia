-- Prove2me | Theorems.hex_e6.hex_73.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_right_type_action_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.right_type_action_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:48:27.85098+00:00
-- url     : https://prove2.me/theorems/e673cb43-93f5-599d-be42-aab15fd47f6b
-- title:
--   Smooth Transfer Regularity: right type action holds
-- statement:
--   The Smooth Transfer Regularity construction uses the right type action holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightTypeActionHolds.lean#L90-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightTypeActionHolds.lean#L90-L109

import Definitions.hex_83.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightTypeAction0
import Definitions.hex_80.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightTypeAction
import Definitions.hex_ae.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightTypeActionHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.right_type_action_holds : RightTypeAction0 := by sorry
