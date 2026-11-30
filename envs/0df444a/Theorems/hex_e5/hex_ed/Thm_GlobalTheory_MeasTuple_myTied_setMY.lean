-- Prove2me | Theorems.hex_e5.hex_ed.Thm_GlobalTheory_MeasTuple_myTied_setMY
-- name    : GlobalTheory.MeasTuple.myTied_setMY
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:58:19.441074+00:00
-- url     : https://prove2.me/theorems/e5ed45e8-b01c-5db4-aabc-73fecd928be9
-- title:
--   Meas Tuple: my Tied set MY
-- statement:
--   The Meas Tuple construction uses the my Tied set MY property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/IsEmptyPlacesReferenceTuple.lean#L48-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/IsEmptyPlacesReferenceTuple.lean#L48-L48

import Mathlib
import Definitions.hex_1d.hex_b6.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedMY
import Definitions.hex_8e.hex_bf.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeilUnr
import Definitions.hex_b9.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_IsEmptyPlacesReferenceTuple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory GlobalTheory.MeasTuple
variable {D : D7}

theorem GlobalTheory.MeasTuple.myTied_setMY (X : ThetaX D) (Z : DivX D) : ThetaDivisorCompatibility (setMY X Z) Z := by sorry
