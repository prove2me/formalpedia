-- Prove2me | Theorems.hex_fc.hex_3f.Thm_QuantumChannel_choi_outer_product_kraus_apply
-- name    : QuantumChannel.choi_outer_product_kraus_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:41:57.034817+00:00
-- url     : https://prove2.me/theorems/fc3f747d-cb76-5b59-90ee-27ef407c15d4
-- title:
--   Quantum Channel: choi outer product kraus apply
-- statement:
--   The Quantum Channel construction uses the choi outer product kraus apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/ChoiKraus.lean#L237-L261
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/ChoiKraus.lean#L237-L261

import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem QuantumChannel.choi_outer_product_kraus_apply
    {κ : Type u} [DecidableEq κ] [Fintype κ]
    (b : Module.Basis ι ℂ ℋ₁) (Φ : T ℋ₁ ℋ₂)
    (u : κ → ℋ₂ ⊗[ℂ] ℋ₁)
    (hΦ : choi b Φ = ∑ a : κ, outer_product (u a) (u a))
    (X : L ℋ₁) :
    let A : κ → (ℋ₁ →ₗ[ℂ] ℋ₂) :=
      fun a => (vecLinearEquiv (ℋ₁ := ℋ₂) b).symm (u a)
    Φ X = ∑ a : κ, (A a).comp (X.comp (LinearMap.adjoint (A a))) := by sorry
