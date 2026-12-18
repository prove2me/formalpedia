-- Prove2me | Theorems.hex_dd.hex_a9.Thm_UpperTheory_trace_pullback_identity
-- name    : UpperTheory.trace_pullback_identity
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T03:49:14.416179+00:00
-- url     : https://prove2.me/theorems/dda9a2bb-358f-5b05-bba6-2a4572f7e2e6
-- title:
--   Upper Theory: trace pullback identity
-- statement:
--   The Upper Theory construction uses the trace pullback identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TracePullbackIdentity.lean#L90-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TracePullbackIdentity.lean#L90-L163

import Mathlib
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
import Definitions.hex_f5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsMonHomFactorOfFlatSurjective
import Definitions.hex_ff.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSurjectiveQcPow
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVectorEqNsmulOfAdelicNsmulStatement
import Definitions.hex_23.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDvdOfEqNatMulIntegralAdeleAwayFromPStatement
import Definitions.hex_96.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsIsoCompEqOfSiegRelBy
import Definitions.hex_4b.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeMulNFiniteFlatSurjective
import Definitions.hex_cb.hex_0c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TracePullbackIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.LKTrip GlobalTheory.LKGeo
open UpperTheory.Gal.Int.Geo
open scoped TensorProduct
open GlobalTheory.UPel.HT.SiegFactor

theorem UpperTheory.trace_pullback_identity : TrBack := by sorry
