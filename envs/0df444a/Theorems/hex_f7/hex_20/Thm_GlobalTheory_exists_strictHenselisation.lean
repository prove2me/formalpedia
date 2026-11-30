-- Prove2me | Theorems.hex_f7.hex_20.Thm_GlobalTheory_exists_strictHenselisation
-- name    : GlobalTheory.exists_strictHenselisation
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:24:48.464704+00:00
-- url     : https://prove2.me/theorems/f720358e-b4e4-52e8-9a93-465567ca1dea
-- title:
--   Global Theory: exists strict Henselisation
-- statement:
--   The Global Theory construction uses the exists strict Henselisation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStrictHenselisation.lean#L10-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStrictHenselisation.lean#L10-L47

import Mathlib
import Definitions.hex_72.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHenselisationStatement
import Definitions.hex_00.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStrictHenselisationOfHenselianStatement
import Definitions.hex_e1.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndEtaleLocalizedPiecesTransStatement
import Definitions.hex_1f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStrictHenselisation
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

theorem GlobalTheory.exists_strictHenselisation : ∀ (R : Type) [CommRing R] [IsLocalRing R] (Ω : Type) [Field Ω] [Algebra (ResidueField R) Ω] [IsSepClosure (ResidueField R) Ω], ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : HenselianLocalRing S) (_ : IsLocalHom (algebraMap R S)), IsSepClosed (ResidueField S) ∧ Module.Flat R S ∧ (maximalIdeal R).map (algebraMap R S) = maximalIdeal S ∧ Nonempty (ResidueField S ≃ₐ[ResidueField R] Ω) ∧ (∃ (ι : Type) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι) (Si : ι → Subalgebra R S), Monotone Si ∧ (∀ s : S, ∃ i, s ∈ Si i) ∧ ∀ i, ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.Etale R A) (q : Ideal A) (_ : q.IsPrime), Nonempty (Localization.AtPrime q ≃ₐ[R] Si i)) := by sorry
