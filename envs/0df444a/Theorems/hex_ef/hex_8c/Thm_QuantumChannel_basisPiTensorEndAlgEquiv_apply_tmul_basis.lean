-- Prove2me | Theorems.hex_ef.hex_8c.Thm_QuantumChannel_basisPiTensorEndAlgEquiv_apply_tmul_basis
-- name    : QuantumChannel.basisPiTensorEndAlgEquiv_apply_tmul_basis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:38:13.064866+00:00
-- url     : https://prove2.me/theorems/ef8c7121-cb2e-5b48-b467-e90435cecd6f
-- title:
--   Quantum Channel: basis Pi Tensor End Alg Equiv apply tmul basis
-- statement:
--   The Quantum Channel construction uses the basis Pi Tensor End Alg Equiv apply tmul basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/TensorModel.lean#L113-L130
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/TensorModel.lean#L113-L130

import Definitions.hex_3e.hex_24.Def_Quantum_QuantumMechanics_Channel_AmplificationCore
import Definitions.hex_41.hex_6a.Def_Quantum_QuantumMechanics_Channel_TensorModel
set_option autoImplicit true
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem QuantumChannel.basisPiTensorEndAlgEquiv_apply_tmul_basis
    (n : ℕ) (b : OrthonormalBasis (Fin n) ℂ ℋ₁)
    (A : L (DS n ℋ₂)) (x : ℋ₂) (j : Fin n) :
    basisPiTensorEndAlgEquiv (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂) n b A (x ⊗ₜ[ℂ] b j) =
      ∑ i : Fin n, ((ampCStarEquiv n ℋ₂ A) i j) x ⊗ₜ[ℂ] b i := by sorry
