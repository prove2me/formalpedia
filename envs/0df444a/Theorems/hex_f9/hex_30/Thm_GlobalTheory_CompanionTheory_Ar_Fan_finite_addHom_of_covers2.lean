-- Prove2me | Theorems.hex_f9.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_Fan_finite_addHom_of_covers2
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.finite_addHom_of_covers2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:20:36.074385+00:00
-- url     : https://prove2.me/theorems/f9304518-c196-5941-87e2-cf8fa9fab2f2
-- title:
--   Fan: finite add Hom of covers2
-- statement:
--   The Fan construction uses the finite add Hom of covers2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/IntEqZeroOfForallTwoPowDvd.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/IntEqZeroOfForallTwoPowDvd.lean#L45-L51

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_dc.hex_85.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_IntEqZeroOfForallTwoPowDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan

theorem GlobalTheory.CompanionTheory.Ar.Fan.finite_addHom_of_covers2 : ∀ (X : Type) [AddCommGroup X] [Module.Finite ℤ X] [Module.Free ℤ X] (ι : Type)
    [Finite ι] (a : ι → X), Covers2 a → ∀ F : Set X, F.Finite → {f : X →+ X | ∀ i, f (a i) ∈ F}.Finite := by sorry
