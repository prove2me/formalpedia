-- Prove2me | Theorems.hex_fc.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_SqAdd_mk_eq_redMap_comp
-- name    : GlobalTheory.CompanionTheory.Ar.SqAdd.mk_eq_redMap_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:27:16.280528+00:00
-- url     : https://prove2.me/theorems/fc37b755-b7c2-5d1e-b97e-26e3628058f3
-- title:
--   Sq Add: mk eq red Map comp
-- statement:
--   The Sq Add construction uses the mk eq red Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TangentSectionAdditive.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TangentSectionAdditive.lean#L42-L48

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_48.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FirstOrderPointsCommuteStatement
import Definitions.hex_ad.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentSectionAdditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SqAdd
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
variable {S : Scheme.{0}} {C B : Type} [CommRing C] [CommRing B]

theorem GlobalTheory.CompanionTheory.Ar.SqAdd.mk_eq_redMap_comp :
    Ideal.Quotient.mk (epsIdeal B) = (redMap B).comp (TrivSqZeroExt.fstHom B B B).toRingHom := by sorry
