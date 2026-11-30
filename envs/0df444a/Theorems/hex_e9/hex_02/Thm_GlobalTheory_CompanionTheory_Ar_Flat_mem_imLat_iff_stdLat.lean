-- Prove2me | Theorems.hex_e9.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_Flat_mem_imLat_iff_stdLat
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.mem_imLat_iff_stdLat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:13:59.710962+00:00
-- url     : https://prove2.me/theorems/e9023941-b7be-53f0-bcf2-d0903a2845b8
-- title:
--   Flat: mem im Lat iff std Lat
-- statement:
--   The Flat construction uses the mem im Lat iff std Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FamilyHodgeLatticeData.lean#L15-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FamilyHodgeLatticeData.lean#L15-L39

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_57.hex_02.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FamilyGivesConjugateLieData
import Definitions.hex_dd.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FamilyHodgeLatticeData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory.CompanionTheory.Ar.Conj.Fam GlobalTheory.CompanionTheory.Ar.Crv.Inhab

theorem GlobalTheory.CompanionTheory.Ar.Flat.mem_imLat_iff_stdLat {K : Type} [Field K] (C : ACurve K) {d : ℕ} (i : C.I)
    (T : ((Fin d → K) × (Fin d → K)) →ₗ[K] (Fin d → K) × (Fin d → K)) (y : (Fin d → K) × (Fin d → K)) :
    y ∈ imLat C i T ↔ y ∈ stdLat (C.v i).valuationSubring.toSubring T := by sorry
