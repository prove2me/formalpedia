-- Prove2me | Theorems.hex_f1.hex_f4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ModerateGrowthSchwartz_half_add_half
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz.half_add_half
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:17:57.736475+00:00
-- url     : https://prove2.me/theorems/f1f4f846-1e0f-5872-ba13-0a77b5c05059
-- title:
--   Moderate Growth Schwartz: half add half
-- statement:
--   The Moderate Growth Schwartz construction uses the half add half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ModerateGrowthSchwartz.lean#L124-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ModerateGrowthSchwartz.lean#L124-L125

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_29.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ModerateGrowthSchwartz
import Theorems.hex_93.hex_30.Thm_Formalism_LogVandermondeBounds_StandardLattice_half_add_half

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory GlobalTheory.Doubling
open scoped TensorProduct ENNReal NNReal ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (A B : HSp D)
variable {A B}
variable (A B)

theorem GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz.half_add_half : half D + half D = 1 := by sorry
