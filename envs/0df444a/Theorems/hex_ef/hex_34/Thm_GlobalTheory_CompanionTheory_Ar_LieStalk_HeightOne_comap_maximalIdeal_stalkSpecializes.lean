-- Prove2me | Theorems.hex_ef.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_LieStalk_HeightOne_comap_maximalIdeal_stalkSpecializes
-- name    : GlobalTheory.CompanionTheory.Ar.LieStalk.HeightOne.comap_maximalIdeal_stalkSpecializes
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:10:45.351229+00:00
-- url     : https://prove2.me/theorems/ef343797-5d8a-552f-b5a9-06e608212287
-- title:
--   Height One: comap maximal Ideal stalk Specializes
-- statement:
--   The Height One construction uses the comap maximal Ideal stalk Specializes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HeightOnePrimeDvrStalk.lean#L23-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HeightOnePrimeDvrStalk.lean#L23-L35

import Mathlib
import Definitions.hex_96.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecStalkSpecializesComp
import Definitions.hex_e3.hex_02.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightOnePrimeDvrStalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieStalk
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieStalk GlobalTheory.CompanionTheory.Ar.LieStalk.HeightOne

theorem GlobalTheory.CompanionTheory.Ar.LieStalk.HeightOne.comap_maximalIdeal_stalkSpecializes {X : Scheme.{0}} {x y : X} (h : x ⤳ y)
    (P : PrimeSpectrum (X.presheaf.stalk y)) (hP : X.fromSpecStalk y P = x) :
    (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.stalkSpecializes h).hom = P.asIdeal := by sorry
