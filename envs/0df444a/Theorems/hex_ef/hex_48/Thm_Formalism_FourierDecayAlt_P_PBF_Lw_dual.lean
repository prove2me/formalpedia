-- Prove2me | Theorems.hex_ef.hex_48.Thm_Formalism_FourierDecayAlt_P_PBF_Lw_dual
-- name    : Formalism.FourierDecayAlt.P.PBF.Lw_dual
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T08:03:10.676535+00:00
-- url     : https://prove2.me/theorems/ef481152-b92b-4a8d-9b20-7a97fdc25067
-- title:
--   PBF: Lw dual
-- statement:
--   The PBF construction uses the Lw dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L543-L564
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L543-L564

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd

theorem Formalism.FourierDecayAlt.P.PBF.Lw_dual (ys : List ℝ) (w : List C.Letter) :
    (Lw ys w).map dl ++ Ww ys w = (D.positionted (KB.minusW ys w)).map (castL (len_pm ys w)) := by sorry
