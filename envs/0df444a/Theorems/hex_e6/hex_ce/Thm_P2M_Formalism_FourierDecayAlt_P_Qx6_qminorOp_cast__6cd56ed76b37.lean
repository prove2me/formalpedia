-- Prove2me | Theorems.hex_e6.hex_ce.Thm_P2M_Formalism_FourierDecayAlt_P_Qx6_qminorOp_cast__6cd56ed76b37
-- name    : P2M_Formalism_FourierDecayAlt_P_Qx6_qminorOp_cast__6cd56ed76b37
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:49:37.737846+00:00
-- url     : https://prove2.me/theorems/e6cec1be-092f-5fc5-aac8-469c888a8d4b
-- title:
--   P2 M Formalism Fourier Decay Alt P Qx6 qminor Op cast  6cd56ed76b37: P2 M Formalism Fourier Decay Alt P Qx6 qminor Op cast  6cd56ed76b37
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Qx6 qminor Op cast  6cd56ed76b37 construction uses the P2 M Formalism Fourier Decay Alt P Qx6 qminor Op cast  6cd56ed76b37 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMStepA.lean#L279-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMStepA.lean#L279-L284

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_df.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInvariantCellAction
import Definitions.hex_09.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMStepA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
open Matrix

theorem P2M_Formalism_FourierDecayAlt_P_Qx6_qminorOp_cast__6cd56ed76b37 {n t t' : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (Eop : Fin n → Fin n → (Matrix (Fin n) (Fin n) ℂ → X) → (Matrix (Fin n) (Fin n) ℂ → X))
    (h : t = t') (a b : Fin t' → Fin n) (u : ℂ) :
    qminorOp Eop (a ∘ Fin.cast h) (b ∘ Fin.cast h) u = qminorOp Eop a b u := by sorry

alias «Formalism».«FourierDecayAlt».«P».«Qx6».«qminorOp_cast'» := P2M_Formalism_FourierDecayAlt_P_Qx6_qminorOp_cast__6cd56ed76b37
