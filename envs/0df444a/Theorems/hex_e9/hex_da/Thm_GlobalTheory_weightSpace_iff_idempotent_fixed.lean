-- Prove2me | Theorems.hex_e9.hex_da.Thm_GlobalTheory_weightSpace_iff_idempotent_fixed
-- name    : GlobalTheory.weightSpace_iff_idempotent_fixed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:08:35.394811+00:00
-- url     : https://prove2.me/theorems/e9da1ec4-efd3-42d2-a536-b6269b62c665
-- title:
--   Global Theory: weight Space iff idempotent fixed
-- statement:
--   The Global Theory construction uses the weight Space iff idempotent fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightSpaceIffIdempotentFixed.lean#L7-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightSpaceIffIdempotentFixed.lean#L7-L91

import Mathlib
import Definitions.hex_75.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightSpaceIffIdempotentFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
universe u
open GlobalTheory

theorem GlobalTheory.weightSpace_iff_idempotent_fixed : ∀ (k : Type) [Field k] (C : Type) [CommRing C] (M : Type u) [AddCommGroup M] [Module k M] [Module (k ⊗[ℤ] C) M] [IsScalarTower k (k ⊗[ℤ] C) M] [FiniteDimensional k M] (χ : C →+* k) (e : k ⊗[ℤ] C), IsIdempotentElem e → (Algebra.TensorProduct.lift (Algebra.ofId k k) χ.toIntAlgHom (fun _ _ => Commute.all _ _) : k ⊗[ℤ] C →ₐ[k] k) e = 1 → (∀ a, (Algebra.TensorProduct.lift (Algebra.ofId k k) χ.toIntAlgHom (fun _ _ => Commute.all _ _) : k ⊗[ℤ] C →ₐ[k] k) a = 0 → IsNilpotent (e * a)) → ∀ m : M, m ∈ (⨅ c : C, Module.End.maxGenEigenspace (DistribSMul.toLinearMap k M ((1 : k) ⊗ₜ[ℤ] c)) (χ c)) ↔ e • m = m := by sorry
