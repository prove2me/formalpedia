-- Prove2me | Theorems.hex_f6.hex_85.Thm_Formalism_FourierDecayAlt_P_qr_ecLie_of
-- name    : Formalism.FourierDecayAlt.P.qr_ecLie_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T17:04:35.524322+00:00
-- url     : https://prove2.me/theorems/f685baf3-cdc9-5b31-84d0-7a29942ed4af
-- title:
--   P: qr ec Lie of
-- statement:
--   The P construction uses the qr ec Lie of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LieListProducts.lean#L108-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LieListProducts.lean#L108-L155

import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_fa.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliCoordinates
import Definitions.hex_83.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieListProducts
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open LieListProducts

theorem Formalism.FourierDecayAlt.P.qr_ecLie_of : Qr.DOpLin → Qr.DOpBracket → Qr.EcLie := by sorry
