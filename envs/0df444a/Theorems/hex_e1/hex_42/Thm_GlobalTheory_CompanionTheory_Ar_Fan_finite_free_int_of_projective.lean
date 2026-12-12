-- Prove2me | Theorems.hex_e1.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_Fan_finite_free_int_of_projective
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.finite_free_int_of_projective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:21:49.818481+00:00
-- url     : https://prove2.me/theorems/e142d6fa-544d-53c1-8401-21ffbf2d9a65
-- title:
--   Fan: finite free int of projective
-- statement:
--   The Fan construction uses the finite free int of projective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsPsdFormsCoverContactSet.lean#L12-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsPsdFormsCoverContactSet.lean#L12-L32

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_dc.hex_85.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_IntEqZeroOfForallTwoPowDvd
import Definitions.hex_1d.hex_cc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsFiniteBelowModTwo
import Definitions.hex_e8.hex_d9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsPsdFormsCoverContactSet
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

theorem GlobalTheory.CompanionTheory.Ar.Fan.finite_free_int_of_projective (O : Type) [CommRing O] [IsDomain O] [CharZero O] [Module.Finite ℤ O]
    (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X] :
    Module.Finite ℤ X ∧ Module.Free ℤ X := by sorry
