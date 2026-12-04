-- Prove2me | Theorems.hex_ef.hex_d2.Thm_Formalism_FourierDecayAlt_P_CutBP_TDM_gN_ball_compact
-- name    : Formalism.FourierDecayAlt.P.CutBP.TDM.gN_ball_compact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:47:16.611605+00:00
-- url     : https://prove2.me/theorems/efd2823c-7d5f-55d1-9f36-58d5225d9ac6
-- title:
--   TDM: g N ball compact
-- statement:
--   The TDM construction uses the g N ball compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTopFormTDMSE.lean#L62-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTopFormTDMSE.lean#L62-L72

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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutBP.TDM.gN_ball_compact (k r : ℕ) (R : ℝ) : IsCompact {g : B.Mat k r | B.gN g ≤ R} := by sorry
