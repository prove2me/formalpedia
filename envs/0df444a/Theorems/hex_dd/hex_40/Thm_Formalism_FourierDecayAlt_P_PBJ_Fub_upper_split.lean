-- Prove2me | Theorems.hex_dd.hex_40.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_upper_split
-- name    : Formalism.FourierDecayAlt.P.PBJ.Fub.upper_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:09:38.553564+00:00
-- url     : https://prove2.me/theorems/dd40e4a2-5002-5cba-88dc-ff10a41a3736
-- title:
--   Fub: upper split
-- statement:
--   The Fub construction uses the upper split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FubiniHeadLastPart.lean#L244-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FubiniHeadLastPart.lean#L244-L269

import Definitions.hex_5d.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostDensOfParts
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_2a.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCellsOfParts
import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Theorems.hex_e0.hex_f0.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_upper_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Fub
variable {p s : ℕ}
variable (p s)

theorem Formalism.FourierDecayAlt.P.PBJ.Fub.upper_split (u : G.UT (p + s) → ℂ) :
    G.upper u = U.blk2 (G.upper (u1 p s u)) (Bm p s u) 0 (G.upper (u2 p s u)) := by sorry
