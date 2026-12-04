-- Prove2me | Theorems.hex_fc.hex_b1.Thm_Formalism_FourierDecayAlt_P_LastBlockContinuity_omLong_continuousOn
-- name    : Formalism.FourierDecayAlt.P.LastBlockContinuity.omLong_continuousOn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:11:32.095491+00:00
-- url     : https://prove2.me/theorems/fcb1cfe3-5790-52e9-b441-4b4fd9ed540a
-- title:
--   Last Block Continuity: om Long continuous On
-- statement:
--   The Last Block Continuity construction uses the om Long continuous On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OmLongContinuousOn.lean#L72-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OmLongContinuousOn.lean#L72-L139

import Definitions.hex_a6.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostermanDensityOfParts
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
import Definitions.hex_ba.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBTAsm
import Definitions.hex_14.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThetaCompactSupport
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_1c.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OmLongContinuousOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LastBlockContinuity
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

theorem Formalism.FourierDecayAlt.P.LastBlockContinuity.omLong_continuousOn (β : ℂ) (m : ℕ) (Ψ : G.Mat (m + 1) → V) (hΨc : Continuous Ψ) (K a : ℝ)
    (ha : 2 * (((m : ℝ) + 1) * ((m : ℝ) + 1)) < a) (hK : ∀ Z, ‖Ψ Z‖ ≤ K * (1 + ‖Z‖) ^ (-a)) :
    ContinuousOn (G.OmLong β m Ψ) {0}ᶜ := by sorry
