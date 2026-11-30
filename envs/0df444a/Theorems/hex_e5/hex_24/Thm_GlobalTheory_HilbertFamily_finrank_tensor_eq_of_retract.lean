-- Prove2me | Theorems.hex_e5.hex_24.Thm_GlobalTheory_HilbertFamily_finrank_tensor_eq_of_retract
-- name    : GlobalTheory.HilbertFamily.finrank_tensor_eq_of_retract
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:04:11.163789+00:00
-- url     : https://prove2.me/theorems/e5244380-0076-5567-8c34-a54e6242ffe7
-- title:
--   Hilbert Family: finrank tensor eq of retract
-- statement:
--   The Hilbert Family construction uses the finrank tensor eq of retract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/FiniteSetOfHilbertFunctionsFibres.lean#L17-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/FiniteSetOfHilbertFunctionsFibres.lean#L17-L47

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_85.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteSetOfHilbertFunctionsFibres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory
open GlobalTheory.HilbertFamily
open MvPolynomial

theorem GlobalTheory.HilbertFamily.finrank_tensor_eq_of_retract {A M N : Type} [CommRing A] [IsDomain A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module.Finite A N]
    (i : N →ₗ[A] M) (r : M →ₗ[A] N) (hri : r ∘ₗ i = LinearMap.id) (a : A)
    (ha : ∀ (B : Type) [CommRing B] [Algebra A B], IsUnit (algebraMap A B a) →
      Module.Free B (B ⊗[A] M))
    (K : Type) [Field K] [Algebra A K] (hK : algebraMap A K a ≠ 0) :
    Module.finrank K (K ⊗[A] N) =
      Module.finrank (FractionRing A) (FractionRing A ⊗[A] N) := by sorry
