-- Prove2me | Theorems.hex_f1.hex_13.Thm_Formalism_FourierDecayAlt_P_PBL_three_le_len
-- name    : Formalism.FourierDecayAlt.P.PBL.three_le_len
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:53:09.422527+00:00
-- url     : https://prove2.me/theorems/f113dd28-f0f6-5977-bfca-c927b0a413fc
-- title:
--   PBL: three le len
-- statement:
--   The PBL construction uses the three le len property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OneAddPowLeExp.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OneAddPowLeExp.lean#L47-L49

import Definitions.hex_7d.hex_78.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopRatio
import Definitions.hex_e0.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutIntervalLong
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_3a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaFactorisation
import Definitions.hex_46.hex_ab.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneAddPowLeExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt NumberField Finset
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.PBL.three_le_len (N I : ℝ) (hN : 20 ≤ N) (h : 6 * N ^ 3 + 6 * N ≤ I) : 3 ≤ I := by sorry
