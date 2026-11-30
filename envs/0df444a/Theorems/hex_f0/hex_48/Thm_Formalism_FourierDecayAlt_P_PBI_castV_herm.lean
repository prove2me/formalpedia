-- Prove2me | Theorems.hex_f0.hex_48.Thm_Formalism_FourierDecayAlt_P_PBI_castV_herm
-- name    : Formalism.FourierDecayAlt.P.PBI.castV_herm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:35:46.730514+00:00
-- url     : https://prove2.me/theorems/f0489625-5c90-5f5f-ae66-bf3b03d2cdaf
-- title:
--   PBI: cast V herm
-- statement:
--   The PBI construction uses the cast V herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DetCornerMatrixLevelZero.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DetCornerMatrixLevelZero.lean#L22-L25

import Definitions.hex_04.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DframeCommute
import Definitions.hex_4a.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormAnisotropicPart
import Definitions.hex_e7.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentLevelZeroEqOne
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_2c.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DetCornerMatrixLevelZero
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
variable {k : ℕ}

theorem Formalism.FourierDecayAlt.P.PBI.castV_herm {a b : ℕ} (h : a = b) (v w : Fin (2 * a + k + 1) → ℂ) :
    herm (Hpk k b) (D.castV h v) (D.castV h w) = herm (Hpk k a) v w := by sorry
