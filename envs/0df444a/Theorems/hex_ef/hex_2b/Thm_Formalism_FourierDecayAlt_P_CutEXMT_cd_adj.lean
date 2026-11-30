-- Prove2me | Theorems.hex_ef.hex_2b.Thm_Formalism_FourierDecayAlt_P_CutEXMT_cd_adj
-- name    : Formalism.FourierDecayAlt.P.CutEXMT.cd_adj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:34:05.887877+00:00
-- url     : https://prove2.me/theorems/ef2b9156-e053-560c-9e43-3fbcd0cc5596
-- title:
--   Cut EXMT: cd adj
-- statement:
--   The Cut EXMT construction uses the cd adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXMTB.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXMTB.lean#L22-L33

import Definitions.hex_fd.hex_ad.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTA
import Definitions.hex_7e.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEXMT
open Formalism.FourierDecayAlt
variable {m : ℕ}

theorem Formalism.FourierDecayAlt.P.CutEXMT.cd_adj (i j : Fin m) : ContDiff ℝ ∞ (fun M : Fin m → Fin m → ℂ => (Matrix.of M).adjugate i j) := by sorry
