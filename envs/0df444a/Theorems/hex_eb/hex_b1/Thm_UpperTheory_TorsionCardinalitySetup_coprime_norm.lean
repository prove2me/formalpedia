-- Prove2me | Theorems.hex_eb.hex_b1.Thm_UpperTheory_TorsionCardinalitySetup_coprime_norm
-- name    : UpperTheory.TorsionCardinalitySetup.coprime_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:24:14.611293+00:00
-- url     : https://prove2.me/theorems/ebb1f720-f963-52f4-ab7f-bd59bba1018b
-- title:
--   Torsion Cardinality Setup: coprime norm
-- statement:
--   The Torsion Cardinality Setup construction uses the coprime norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TraceIdentityOfTjElement.lean#L515-L524
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TraceIdentityOfTjElement.lean#L515-L524

import Mathlib
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVectorEqNsmulOfAdelicNsmulStatement
import Definitions.hex_23.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDvdOfEqNatMulIntegralAdeleAwayFromPStatement
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionEqLatticeVectorAddNsmulStatement
import Definitions.hex_35.hex_d5.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TraceIdentityOfTjElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev GlobalTheory.LKTrip GlobalTheory.LKGeo
open UpperTheory.Gal.Int.Geo
open scoped TensorProduct
open UpperTheory UpperTheory.TorsionCardinalitySetup
variable {p : ℕ} [Fact p.Prime] {D : Datum p}

theorem UpperTheory.TorsionCardinalitySetup.coprime_norm {q : ℕ} (𝔴 : Ideal (𝓞 D.F)) (hq : q.Prime) (hne : q ≠ p) (hmem : (q : 𝓞 D.F) ∈ 𝔴) :
    (Ideal.absNorm 𝔴).Coprime p ∧ 0 < Ideal.absNorm 𝔴 := by sorry
