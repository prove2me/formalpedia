-- Prove2me | Theorems.hex_f8.hex_45.Thm_GlobalTheory_FlagMeas_Model_mU_act
-- name    : GlobalTheory.FlagMeas.Model.mU_act
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:36:12.963613+00:00
-- url     : https://prove2.me/theorems/f845ba63-16cc-5d5a-b19a-9620cd92a2bd
-- title:
--   Model: m U act
-- statement:
--   The Model construction uses the m U act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/IsIsotropicFlagUnitaryOneOne.lean#L227-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/IsIsotropicFlagUnitaryOneOne.lean#L227-L230

import Mathlib
import Definitions.hex_84.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DefClassNum
import Definitions.hex_27.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsIsotropicFlagUnitaryOneOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.Model
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas

theorem GlobalTheory.FlagMeas.Model.mU_act (a : ℂ) : uMat mU *ᵥ (a • ![1, 1]) = (2 * a) • ![1, 1] := by sorry
