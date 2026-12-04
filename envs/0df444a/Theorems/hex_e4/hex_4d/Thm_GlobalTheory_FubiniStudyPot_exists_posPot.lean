-- Prove2me | Theorems.hex_e4.hex_4d.Thm_GlobalTheory_FubiniStudyPot_exists_posPot
-- name    : GlobalTheory.FubiniStudyPot.exists_posPot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:51:23.275583+00:00
-- url     : https://prove2.me/theorems/e44d9de5-f404-5ce5-aeea-c0a848ec5eee
-- title:
--   Fubini Study Pot: exists pos Pot
-- statement:
--   The Fubini Study Pot construction uses the exists pos Pot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveAtlasPositivePotential.lean#L109-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveAtlasPositivePotential.lean#L109-L127

import Mathlib
import Definitions.hex_a9.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BoundaryPolynomialFunctions
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_8b.hex_a1.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCutA
import Definitions.hex_ce.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialMinusSmallMultiplePsh
import Definitions.hex_5a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogNormPositiveStatement
import Definitions.hex_00.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveAtlasPositivePotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FubiniStudyPot
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions
open scoped ContDiff LinearAlgebra.Projectivization
noncomputable section
variable {n : ℕ} {Y : Type} [TopologicalSpace Y]

theorem GlobalTheory.FubiniStudyPot.exists_posPot : ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] (B : FinHolAtlas n Y),
    IsProjective B → ∃ Om : LocPot Y, IsPotential B Om ∧ IsPosPot B Om := by sorry
