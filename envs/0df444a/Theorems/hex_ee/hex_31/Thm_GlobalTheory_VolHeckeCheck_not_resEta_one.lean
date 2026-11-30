-- Prove2me | Theorems.hex_ee.hex_31.Thm_GlobalTheory_VolHeckeCheck_not_resEta_one
-- name    : GlobalTheory.VolHeckeCheck.not_resEta_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:10:11.657456+00:00
-- url     : https://prove2.me/theorems/ee314a08-6528-5a0f-a31e-a634fa70a6a4
-- title:
--   Vol Hecke Check: not res Eta one
-- statement:
--   The Vol Hecke Check construction uses the not res Eta one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/NotHasInfExpThird.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/NotHasInfExpThird.lean#L42-L46

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_05.hex_9d.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NotHasInfExpThird
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.VolHeckeCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.VolHeckeCheck.not_resEta_one (D : D7) : ¬ ResEta D 1 1 := by sorry
