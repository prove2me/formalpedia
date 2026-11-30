-- Prove2me | Theorems.hex_f6.hex_40.Thm_Formalism_FourierDecayAlt_P5_HerC_thmPActualCpt_of_herClassesCpt
-- name    : Formalism.FourierDecayAlt.P5.HerC.thmPActualCpt_of_herClassesCpt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:04:34.847887+00:00
-- url     : https://prove2.me/theorems/f640f119-e3d4-5b5c-ae91-ae9e07d221e8
-- title:
--   Her C: thm PActual Cpt of her Classes Cpt
-- statement:
--   The Her C construction uses the thm PActual Cpt of her Classes Cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StepFormCptAllOfStepFormAll.lean#L86-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StepFormCptAllOfStepFormAll.lean#L86-L94

import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_29.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QQMemAdjAlgCpt
import Definitions.hex_ed.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerAnalyticFAllOfTop
import Definitions.hex_15.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThmPActualOfAnalytic
import Definitions.hex_9c.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StepFormCptAllOfStepFormAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB

theorem Formalism.FourierDecayAlt.P5.HerC.thmPActualCpt_of_herClassesCpt (hHer : HerClassesCpt) (hWC : WaveCommQQAll) : ThmPActualCpt := by sorry
