-- Prove2me | Theorems.hex_f2.hex_78.Thm_UpperTheory_Gal_W2_placeEx_of
-- name    : UpperTheory.Gal.W2.placeEx_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:04:03.391363+00:00
-- url     : https://prove2.me/theorems/f2785136-c34f-5258-a9bb-d5deff6fa40a
-- title:
--   W2: place Ex of
-- statement:
--   The W2 construction uses the place Ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PPlaceEx.lean#L200-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PPlaceEx.lean#L200-L285

import Definitions.hex_48.hex_75.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_LevelChange
import Definitions.hex_50.hex_2e.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsRationalEquivOfRank
import Definitions.hex_a3.hex_f4.Def_Development_AutomorphicArithmetic_PAdicLatticeApproximation_ExistsRealPeriodIsoOfPolarizedLattice
import Definitions.hex_fb.hex_b7.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LiftBaseChangeRealBijectiveOfLattice
import Definitions.hex_b3.hex_6b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsUnitaryUnitHermitianFormOfCmLattice
import Definitions.hex_35.hex_93.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TraceComplexStructurePlaces
import Definitions.hex_68.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_HermitianCongruentAndPositiveEigenvectorOfSignat
import Definitions.hex_9a.hex_e3.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_PositivityIffGramPosDef
import Definitions.hex_af.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTripleTrivialOverRealsOfGramCongruent
import Definitions.hex_cf.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotMkEqIffPositiveScalarFormIsomorphic
import Definitions.hex_dc.hex_aa.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PPlaceEx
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

theorem UpperTheory.Gal.W2.placeEx_of :
    UpperTheory.Gal.W2.AdCore → UpperTheory.Gal.W2.LatForm → UpperTheory.Gal.W2.PlaceEx := by sorry
