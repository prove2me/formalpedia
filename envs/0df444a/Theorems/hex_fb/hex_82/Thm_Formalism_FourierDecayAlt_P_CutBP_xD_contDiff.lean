-- Prove2me | Theorems.hex_fb.hex_82.Thm_Formalism_FourierDecayAlt_P_CutBP_xD_contDiff
-- name    : Formalism.FourierDecayAlt.P.CutBP.xD_contDiff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:48:40.937803+00:00
-- url     : https://prove2.me/theorems/fb826681-b747-5b16-b311-581786ec2239
-- title:
--   Cut BP: x D cont Diff
-- statement:
--   The Cut BP construction uses the x D cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFCutSup.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFCutSup.lean#L28-L31

import Definitions.hex_21.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomPtw
import Definitions.hex_b1.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFCutSup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Filter Topology
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.xD_contDiff {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (xD φ) := by sorry
