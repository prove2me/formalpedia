-- Prove2me | Theorems.hex_ff.hex_de.Thm_TensorCFC_rpow_lTensor
-- name    : TensorCFC.rpow_lTensor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:52:50.028429+00:00
-- url     : https://prove2.me/theorems/ffde8b5b-4480-5e36-8346-5d461d7d9f3d
-- title:
--   Tensor CFC: rpow l Tensor
-- statement:
--   `CFC.rpow` commutes with `B ↦ 1 ⊗ B` on positive linear endomorphisms.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/TensorCFCCore.lean#L786-L792
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/TensorCFCCore.lean#L786-L792

import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Lagrange
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
set_option autoImplicit true
open QuantumState QuantumChannel TensorProduct
open scoped NNReal Polynomial
open TensorCFC
universe u v
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
attribute [local instance] tensorCFCInst tensorNSCInst

theorem TensorCFC.rpow_lTensor (B : L ℋ₂) (p : ℝ) (hB : 0 ≤ B) :
    CFC.rpow (lTensorStarAlgHom (ℋ₁ := ℋ₁) B) p =
      lTensorStarAlgHom (CFC.rpow B p) := by sorry
