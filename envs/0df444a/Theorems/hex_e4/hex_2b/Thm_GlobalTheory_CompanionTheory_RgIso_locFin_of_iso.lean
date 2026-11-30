-- Prove2me | Theorems.hex_e4.hex_2b.Thm_GlobalTheory_CompanionTheory_RgIso_locFin_of_iso
-- name    : GlobalTheory.CompanionTheory.RgIso.locFin_of_iso
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T16:31:08.497159+00:00
-- url     : https://prove2.me/theorems/e42bb247-7ae8-51a0-b84c-0643168510a5
-- title:
--   Rg Iso: loc Fin of iso
-- statement:
--   The Rg Iso construction uses the loc Fin of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IsWeightOfIntertwine.lean#L106-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IsWeightOfIntertwine.lean#L106-L117

import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_2d.hex_9d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IsWeightOfIntertwine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgIso
open CompanionTheory.RgExh
open Formalism.REAL (GlRel qdet qminor Tm KHighest IsWeight)
open CompanionTheory.D.LK (LocFin IsMin)
open CompanionTheory.D.DSIC (KStab)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgIso.locFin_of_iso {X Y : GMod n} (ε : Fin n → Bool) (h : Iso X Y) (hX : LocFin ε X.E) : LocFin ε Y.E := by sorry
