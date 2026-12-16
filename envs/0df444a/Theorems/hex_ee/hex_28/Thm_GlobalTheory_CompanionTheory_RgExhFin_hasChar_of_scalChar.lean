-- Prove2me | Theorems.hex_ee.hex_28.Thm_GlobalTheory_CompanionTheory_RgExhFin_hasChar_of_scalChar
-- name    : GlobalTheory.CompanionTheory.RgExhFin.hasChar_of_scalChar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:10:12.147532+00:00
-- url     : https://prove2.me/theorems/ee28fbdb-264e-5d69-b85b-b07182422e08
-- title:
--   Rg Exh Fin: has Char of scal Char
-- statement:
--   The Rg Exh Fin construction uses the has Char of scal Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HasCharOfScalChar.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HasCharOfScalChar.lean#L23-L24

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_26.hex_ea.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_Development
import Definitions.hex_dc.hex_cc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharOfScalChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhFin
open CompanionTheory.RgExh CompanionTheory.RgExh.Fin
open Formalism.REAL (GlRel IsUnitary KHighest IsWeight)
open CompanionTheory.D.LK (IsKMod LocFin IsMin)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgExhFin.hasChar_of_scalChar {X : GMod n} {χ : Fin n → ℂ} (h : ScalChar X χ) : HasChar X χ := by sorry
