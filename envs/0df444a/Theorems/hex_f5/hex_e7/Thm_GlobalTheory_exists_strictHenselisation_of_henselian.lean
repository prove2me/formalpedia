-- Prove2me | Theorems.hex_f5.hex_e7.Thm_GlobalTheory_exists_strictHenselisation_of_henselian
-- name    : GlobalTheory.exists_strictHenselisation_of_henselian
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:12:57.003948+00:00
-- url     : https://prove2.me/theorems/f5e7e7cf-0b62-5db5-a06b-7e51a9fd2356
-- title:
--   Global Theory: exists strict Henselisation of henselian
-- statement:
--   The Global Theory construction uses the exists strict Henselisation of henselian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStrictHenselisationOfHenselian.lean#L11-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStrictHenselisationOfHenselian.lean#L11-L36

import Mathlib
import Definitions.hex_84.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOneTmulOfSurjective
import Definitions.hex_5a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatOfForallFinsetSubsetFlatStatement
import Definitions.hex_02.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStrictHenselisationOfHenselian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
open StrictHensOfHens

theorem GlobalTheory.exists_strictHenselisation_of_henselian : ∀ (R : Type) [CommRing R] [HenselianLocalRing R] (Ω : Type) [Field Ω] [Algebra (ResidueField R) Ω] [IsSepClosure (ResidueField R) Ω], ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : HenselianLocalRing S) (_ : IsLocalHom (algebraMap R S)), IsSepClosed (ResidueField S) ∧ Module.Flat R S ∧ (maximalIdeal R).map (algebraMap R S) = maximalIdeal S ∧ Nonempty (ResidueField S ≃ₐ[ResidueField R] Ω) ∧ (∃ (ι : Type) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι) (Si : ι → Subalgebra R S), Monotone Si ∧ (∀ s : S, ∃ i, s ∈ Si i) ∧ ∀ i, ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.Etale R A) (q : Ideal A) (_ : q.IsPrime), Nonempty (Localization.AtPrime q ≃ₐ[R] Si i)) := by sorry
