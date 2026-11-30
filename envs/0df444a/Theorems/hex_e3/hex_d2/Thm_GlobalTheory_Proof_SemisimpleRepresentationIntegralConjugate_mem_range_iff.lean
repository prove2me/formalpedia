-- Prove2me | Theorems.hex_e3.hex_d2.Thm_GlobalTheory_Proof_SemisimpleRepresentationIntegralConjugate_mem_range_iff
-- name    : GlobalTheory.Proof.SemisimpleRepresentationIntegralConjugate.mem_range_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:10:43.809433+00:00
-- url     : https://prove2.me/theorems/e3d286bb-8035-5193-b656-00791dae35d8
-- title:
--   Semisimple Representation Integral Conjugate: mem range iff
-- statement:
--   The Semisimple Representation Integral Conjugate construction uses the mem range iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PolarizedGaloisRep.lean#L208-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PolarizedGaloisRep.lean#L208-L240

import Mathlib
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_39.hex_f4.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DeterminantInTorus
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseChangeInertUnramified
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dd.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsComplDescCompl
import Definitions.hex_c0.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolarizedGaloisRep
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.SemisimpleRepresentationIntegralConjugate
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.DeterminantInTorus
open scoped Pointwise Matrix

theorem GlobalTheory.Proof.SemisimpleRepresentationIntegralConjugate.mem_range_iff {l : ℕ} [Fact l.Prime] {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [Field K] [Algebra O K] [IsFractionRing O K] (ι : K →+* Qbar l)
    (hι : ∀ z : ℤ_[l], ι (algebraMap O K (algebraMap ℤ_[l] O z)) = algebraMap ℚ_[l] (Qbar l) (z : ℚ_[l]))
    (x : K) : x ∈ (algebraMap O K).range ↔ ‖ι x‖ ≤ 1 := by sorry
