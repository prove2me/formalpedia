-- Prove2me | Theorems.hex_e3.hex_d3.Thm_GlobalTheory_T_pic_generic_fibre_quotient_strictHenselisation_no_torsion_alt
-- name    : GlobalTheory.T.pic_generic_fibre_quotient_strictHenselisation_no_torsion_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:15:07.999489+00:00
-- url     : https://prove2.me/theorems/e3d3b3b7-34ba-5667-9ba9-4672b1fa6b61
-- title:
--   T: pic generic fibre quotient strict Henselisation no torsion alt
-- statement:
--   The T construction uses the pic generic fibre quotient strict Henselisation no torsion alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicGenericFibreQuotientStrictHenselisationNoTorsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicGenericFibreQuotientStrictHenselisationNoTorsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicGenericFibreQuotientStrictHenselisationNoTors
import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_d6.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicGenericFibreQuotientStrictHenselisationNoTorsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pic_generic_fibre_quotient_strictHenselisation_no_torsion_alt : ∀ (q : ℕ) [NeZero q] (T : Type) [CommRing T] [IsDomain T] [IsLocalRing T], AIC T → IsUnit (q : T) → ∀ (O : Type) [CommRing O] [Algebra T O] [Algebra (Polynomial T) O] [IsScalarTower T (Polynomial T) O] [HenselianLocalRing O] [IsSepClosed (IsLocalRing.ResidueField O)], (∃ (ι : Type) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι) (Si : ι → Subalgebra (Polynomial T) O), Monotone Si ∧ (∀ s : O, ∃ i, s ∈ Si i) ∧ ∀ i, ∃ (E : Type) (_ : CommRing E) (_ : Algebra (Polynomial T) E) (_ : Algebra.Etale (Polynomial T) E) (P : Ideal E) (_ : P.IsPrime), Nonempty (Localization.AtPrime P ≃ₐ[(Polynomial T)] Si i)) → ∀ (A : Type) [CommRing A] [Algebra (Polynomial T) A] [Algebra T A] [IsScalarTower T (Polynomial T) A] (π : O →ₐ[Polynomial T] A), Function.Surjective π → ∀ c : CommRing.Pic (TensorProduct T (FractionRing T) A), c ^ q = 1 → c = 1 := by sorry
