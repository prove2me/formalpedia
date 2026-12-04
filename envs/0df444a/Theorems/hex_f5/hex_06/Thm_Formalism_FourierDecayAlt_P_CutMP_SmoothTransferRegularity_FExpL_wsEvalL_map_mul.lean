-- Prove2me | Theorems.hex_f5.hex_06.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_FExpL_wsEvalL_map_mul
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.FExpL.wsEvalL_map_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:30:23.454984+00:00
-- url     : https://prove2.me/theorems/f506907b-3dc6-54ac-b5d5-f2bd3334e14f
-- title:
--   FExp L: ws Eval L map mul
-- statement:
--   The FExp L construction uses the ws Eval L map mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LeftGeneratorWordEvaluation.lean#L109-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LeftGeneratorWordEvaluation.lean#L109-L117

import Definitions.hex_d1.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapRWordsOfParts
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_41.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftGeneratorWordEvaluation
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Matrix Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.FExpL
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.FExpL.wsEvalL_map_mul (p : Polynomial ℂ) (φ : List (B.Mat k r) → List (B.Mat k r)) (u : ℂ)
    (f : B.Mat k r → E) (x : B.Mat k r) :
    ∀ ws : List (Polynomial ℂ × List (B.Mat k r)),
      wsEvalL (ws.map fun t => (p * t.1, φ t.2)) u f x = p.eval u • wsEvalL (ws.map fun t => (t.1, φ t.2)) u f x
  := by sorry
