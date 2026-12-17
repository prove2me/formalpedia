-- Prove2me | Theorems.hex_e6.hex_d6.Thm_UpperTheory_Gal_W2_pkOnto_of
-- name    : UpperTheory.Gal.W2.pkOnto_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:22:35.304911+00:00
-- url     : https://prove2.me/theorems/e6d6017d-96c6-53e8-9f6c-42d1cfc7441d
-- title:
--   W2: pk Onto of
-- statement:
--   The W2 construction uses the pk Onto of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PPkOnto.lean#L425-L452
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PPkOnto.lean#L425-L452

import Definitions.hex_2f.hex_97.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PFrameEx
import Definitions.hex_24.hex_04.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PPkOnto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.PELU GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo Polynomial
open scoped Matrix TensorProduct Classical
open UpperTheory.Gal.W2

theorem UpperTheory.Gal.W2.pkOnto_of :
    UpperTheory.Gal.W2.LocLat → UpperTheory.Gal.W2.FApprox → UpperTheory.Gal.W2.FInt → UpperTheory.Gal.W2.PkLat → UpperTheory.Gal.W2.PkPerf → UpperTheory.Gal.W2.OOnto → UpperTheory.Gal.W2.PkOnto := by sorry
