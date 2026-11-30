-- Prove2me | Theorems.hex_de.hex_b2.Thm_GlobalTheory_MeanTop_Inhab_wts_isDiv
-- name    : GlobalTheory.MeanTop.Inhab.wts_isDiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:46:18.043447+00:00
-- url     : https://prove2.me/theorems/deb28a44-a3e3-5815-98b8-f59b96f7c568
-- title:
--   Inhab: wts is Div
-- statement:
--   The Inhab construction uses the wts is Div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DividedWeightUnique.lean#L159-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DividedWeightUnique.lean#L159-L181

import Mathlib
import Definitions.hex_0d.hex_31.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_SlopeBoundOfConditionsWithErrorForFrames
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_8c.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLimDeg
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_31.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DividedWeightUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.L2.Indef.Tree NumberField
noncomputable section
open GlobalTheory GlobalTheory.MeanTop GlobalTheory.MeanTop.Inhab
open Filter Topology

theorem GlobalTheory.MeanTop.Inhab.wts_isDiv (ι : Type) (N kc p T Dd c0 G V : ℕ) (b : ℝ) (hT : 1 ≤ T) :
    (wts ι N kc p T Dd c0 G V b).IsDiv := by sorry
