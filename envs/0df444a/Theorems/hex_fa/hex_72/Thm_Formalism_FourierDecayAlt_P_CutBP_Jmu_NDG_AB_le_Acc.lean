-- Prove2me | Theorems.hex_fa.hex_72.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_NDG_AB_le_Acc
-- name    : Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG.AB_le_Acc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:14:10.452032+00:00
-- url     : https://prove2.me/theorems/fa72fafd-9c75-59a5-b227-407d853786a0
-- title:
--   NDG: AB le Acc
-- statement:
--   The NDG construction uses the AB le Acc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNormDegGCut.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNormDegGCut.lean#L15-L23

import Definitions.hex_a3.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmuDegG
import Definitions.hex_03.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLemB
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_7f.hex_f6.Def_Formalism_PeriodIntegrals_KFinSmooth
import Definitions.hex_16.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.Jmu Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG.AB_le_Acc (k r : ℕ) : B.AB k r ≤ Acc k r := by sorry
