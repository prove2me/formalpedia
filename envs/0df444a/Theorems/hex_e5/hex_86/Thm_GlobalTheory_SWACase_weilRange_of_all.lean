-- Prove2me | Theorems.hex_e5.hex_86.Thm_GlobalTheory_SWACase_weilRange_of_all
-- name    : GlobalTheory.SWACase.weilRange_of_all
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:07.14155+00:00
-- url     : https://prove2.me/theorems/e586c8be-9a15-5f41-8a3d-40b466c7f784
-- title:
--   SWACase: weil Range of all
-- statement:
--   The SWACase construction uses the weil Range of all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/WeilRangeOfAll.lean#L82-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/WeilRangeOfAll.lean#L82-L83

import Mathlib
import Definitions.hex_22.hex_db.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicWitt_981ed1485b636a38
import Definitions.hex_09.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WeilRangeOfAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open GlobalTheory GlobalTheory.SWACase
open GlobalTheory.SWLit

theorem GlobalTheory.SWACase.weilRange_of_all (h : GlobalTheory.Published.SiegelWeilAnisotropicWitt) : WeilRange := by sorry
