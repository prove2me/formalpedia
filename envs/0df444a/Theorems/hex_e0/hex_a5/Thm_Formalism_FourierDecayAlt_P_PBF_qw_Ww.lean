-- Prove2me | Theorems.hex_e0.hex_a5.Thm_Formalism_FourierDecayAlt_P_PBF_qw_Ww
-- name    : Formalism.FourierDecayAlt.P.PBF.qw_Ww
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:41:44.620916+00:00
-- url     : https://prove2.me/theorems/e0a55f0c-f0a6-4b1a-944b-a162e7d307b2
-- title:
--   PBF: qw Ww
-- statement:
--   The PBF construction uses the qw Ww property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L585-L589
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L585-L589

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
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
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.FourierDecayAlt.P.PBF.qw_Ww (q : ℂ → ℂ) (w : List C.Letter) : ∀ (ys : List ℝ) (Y : ℂ), qw q (Ww ys w) Y = qw q (D.positionted w) Y
  := by sorry
