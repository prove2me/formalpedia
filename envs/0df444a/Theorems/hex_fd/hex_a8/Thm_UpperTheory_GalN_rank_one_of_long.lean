-- Prove2me | Theorems.hex_fd.hex_a8.Thm_UpperTheory_GalN_rank_one_of_long
-- name    : UpperTheory.GalN.rank_one_of_long
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:43:00.232435+00:00
-- url     : https://prove2.me/theorems/fda85324-0319-56b2-83df-53cd32277386
-- title:
--   Gal N: rank one of long
-- statement:
--   The Gal N construction uses the rank one of long property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/RankOneOfLong.lean#L165-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/RankOneOfLong.lean#L165-L173

import Definitions.hex_9d.hex_ae.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AllCuspidalOpenBound
import Definitions.hex_24.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SegmentEigenvalueSumFormula
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_86.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_RankOneOfLong
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN
open GlobalTheory
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}

theorem UpperTheory.GalN.rank_one_of_long {Pa : List (Part A.CG)} (hr : rankIso N A Pa = R.nV) {p : Part A.CG} (hp : p ∈ Pa)
    (ha : 1 ≤ p.a) (ht : R.t ≤ p.d) : p.a = 1 := by sorry
