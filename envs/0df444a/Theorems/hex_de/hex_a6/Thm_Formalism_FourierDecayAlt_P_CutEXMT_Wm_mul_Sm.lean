-- Prove2me | Theorems.hex_de.hex_a6.Thm_Formalism_FourierDecayAlt_P_CutEXMT_Wm_mul_Sm
-- name    : Formalism.FourierDecayAlt.P.CutEXMT.Wm_mul_Sm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:46:37.397785+00:00
-- url     : https://prove2.me/theorems/dea6824a-8d42-5adc-b3ef-1e9a5368da43
-- title:
--   Cut EXMT: Wm mul Sm
-- statement:
--   The Cut EXMT construction uses the Wm mul Sm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXMTA.lean#L162-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXMTA.lean#L162-L163

import Definitions.hex_b4.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkTopCut
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerParabolicCoordinates
import Definitions.hex_fd.hex_ad.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTA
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
open scoped ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEXMT
open Formalism.FourierDecayAlt
variable {n : ℕ}

theorem Formalism.FourierDecayAlt.P.CutEXMT.Wm_mul_Sm (Z : Matrix (Fin n) (Fin n) ℂ) : Wm Z * Sm Z = 1 := by sorry
