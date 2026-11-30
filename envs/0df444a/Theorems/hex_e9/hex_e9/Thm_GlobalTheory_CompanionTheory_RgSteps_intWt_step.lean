-- Prove2me | Theorems.hex_e9.hex_e9.Thm_GlobalTheory_CompanionTheory_RgSteps_intWt_step
-- name    : GlobalTheory.CompanionTheory.RgSteps.intWt_step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:31:53.746511+00:00
-- url     : https://prove2.me/theorems/e9e95645-c436-539f-9f63-4e9abaf2f68c
-- title:
--   Rg Steps: int Wt step
-- statement:
--   The Rg Steps construction uses the int Wt step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FiniteDimensionalComapSubtype.lean#L92-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FiniteDimensionalComapSubtype.lean#L92-L93

import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_43.hex_48.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FiniteDimensionalComapSubtype
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgSteps
open CompanionTheory.RgExh
open Formalism.REAL (GlRel IsWeight)
open CompanionTheory.D.LK (LocFin)
open CompanionTheory.D.DSIC (KStab)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgSteps.intWt_step (X : GMod n) (z : ℂ) (h : IntWt X) : IntWt (step X z) := by sorry
