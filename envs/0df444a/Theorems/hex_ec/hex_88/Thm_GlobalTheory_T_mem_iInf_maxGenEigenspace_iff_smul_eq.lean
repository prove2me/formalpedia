-- Prove2me | Theorems.hex_ec.hex_88.Thm_GlobalTheory_T_mem_iInf_maxGenEigenspace_iff_smul_eq
-- name    : GlobalTheory.T.mem_iInf_maxGenEigenspace_iff_smul_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:02:14.847197+00:00
-- url     : https://prove2.me/theorems/ec88fd53-9f6b-4541-b5da-b7eafc8ca73b
-- title:
--   T: mem i Inf max Gen Eigenspace iff smul eq
-- statement:
--   The T construction uses the mem i Inf max Gen Eigenspace iff smul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightSpaceIffIdempotentFixedStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightSpaceIffIdempotentFixedStatement.lean#L7-L8

import Mathlib
import Definitions.hex_75.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightSpaceIffIdempotentFixed
import Mathlib
import Definitions.hex_b2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightSpaceIffIdempotentFixedStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_iInf_maxGenEigenspace_iff_smul_eq : ∀ (k : Type) [Field k] (C : Type) [CommRing C] (M : Type u) [AddCommGroup M] [Module k M] [Module (k ⊗[ℤ] C) M] [IsScalarTower k (k ⊗[ℤ] C) M] [FiniteDimensional k M] (χ : C →+* k) (e : k ⊗[ℤ] C), IsIdempotentElem e → (Algebra.TensorProduct.lift (Algebra.ofId k k) χ.toIntAlgHom (fun _ _ => Commute.all _ _) : k ⊗[ℤ] C →ₐ[k] k) e = 1 → (∀ a, (Algebra.TensorProduct.lift (Algebra.ofId k k) χ.toIntAlgHom (fun _ _ => Commute.all _ _) : k ⊗[ℤ] C →ₐ[k] k) a = 0 → IsNilpotent (e * a)) → ∀ m : M, m ∈ (⨅ c : C, Module.End.maxGenEigenspace (DistribSMul.toLinearMap k M ((1 : k) ⊗ₜ[ℤ] c)) (χ c)) ↔ e • m = m := by sorry
