-- Prove2me | Theorems.hex_f4.hex_7c.Thm_GlobalTheory_MultOneRealised_exists_rep_of_mult_one
-- name    : GlobalTheory.MultOneRealised.exists_rep_of_mult_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:56:54.73391+00:00
-- url     : https://prove2.me/theorems/f47cd71b-0f9c-5e67-83a0-fe7961a773f2
-- title:
--   Mult One Realised: exists rep of mult one
-- statement:
--   The Mult One Realised construction uses the exists rep of mult one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRepRealisingCharOfMultiplicityOne.lean#L121-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRepRealisingCharOfMultiplicityOne.lean#L121-L280

import Mathlib
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_02.hex_54.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_AbByPOfComm
import Definitions.hex_c7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsCharTraceMulIdempotent
import Definitions.hex_ba.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_AsAlgebraHomSurjectiveOfFinrankIntertwiningMapEq
import Definitions.hex_dd.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FiniteGroupFunctionPairingCharacterEqFinrankInte
import Definitions.hex_0a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FiniteGroupFunctionPairingSelfIrreducibleAlgClos
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepRealisingCharOfMultiplicityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FinGL Formalism.L2.DIV Module
noncomputable section
open GlobalTheory GlobalTheory.MultOneRealised
variable {K : Type} [Field K] [CharZero K] {G : Type} [Group G] [Fintype G]
open Module
variable {K : Type} [Field K] [CharZero K] {G : Type} [Group G] [Fintype G]

theorem GlobalTheory.MultOneRealised.exists_rep_of_mult_one : ∀ (K : Type) [Field K] [CharZero K] (G : Type) [Group G] [Fintype G] (χ : G → K), _root_.Formalism.L2.DIV.IsAbsIrrChar χ → ∀ (P : Subgroup G) [Fintype P] (ψ : P →* Kˣ), ∑ h : P, χ (h : G) * (((ψ h)⁻¹ : Kˣ) : K) = (Fintype.card P : K) → ∃ (n : ℕ) (τ : Representation K G (Fin n → K)), 0 < n ∧ Function.Surjective τ.asAlgebraHom ∧ ∀ g, LinearMap.trace K (Fin n → K) (τ g) = χ g := by sorry
