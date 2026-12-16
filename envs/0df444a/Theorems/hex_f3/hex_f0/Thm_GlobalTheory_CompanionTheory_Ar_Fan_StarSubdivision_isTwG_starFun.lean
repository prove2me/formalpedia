-- Prove2me | Theorems.hex_f3.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_Fan_StarSubdivision_isTwG_starFun
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.StarSubdivision.isTwG_starFun
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:10:37.954809+00:00
-- url     : https://prove2.me/theorems/f3f0f3f8-5794-548a-ab10-8578fdf34eff
-- title:
--   Star Subdivision: is Tw G star Fun
-- statement:
--   The Star Subdivision construction uses the is Tw G star Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsStarSubdivision.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsStarSubdivision.lean#L17-L21

import Mathlib
import Definitions.hex_b3.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionInvariantPolyhedralFan
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_31.hex_eb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarDepthTwistedGaloisStatement
import Definitions.hex_b0.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StrictStarFunctionBoundsStatement
import Definitions.hex_29.hex_ee.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarFunctionLinearOnCellStatement
import Definitions.hex_b1.hex_5b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_IsStarOfClausesStatement
import Definitions.hex_5f.hex_a9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarIntegralValuesPolyhedralStatement
import Definitions.hex_00.hex_7b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsStarSubdivision
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.StarSubdivision

theorem GlobalTheory.CompanionTheory.Ar.Fan.StarSubdivision.isTwG_starFun {O : Type} [CommRing O] [Module.Finite ℤ O] {bar : O → O} {w0 : O} {ψ w : InvFun O}
    (hψ : IsTwG w0 ψ) (hd : IsTwG w0 (starDepth bar ψ w)) (K D : ℕ) :
    IsTwG w0 (starFun bar ψ w K D) := by sorry
