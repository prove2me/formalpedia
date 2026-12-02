-- Prove2me | Theorems.hex_e2.hex_ed.Thm_SandwichedRenyiRelativeEntropy_rpow_conj_affine_apply_eigenbasis
-- name    : SandwichedRenyiRelativeEntropy.rpow_conj_affine_apply_eigenbasis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:38:44.308449+00:00
-- url     : https://prove2.me/theorems/e2edac62-6ce4-54fb-bbe8-5288310b9a37
-- title:
--   Sandwiched Renyi Relative Entropy: rpow conj affine apply eigenbasis
-- statement:
--   Action of a diagonal-rpow/affine/diagonal-rpow sandwich on a vector of the
--   fixed eigenbasis.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/NonNeg/ContinuityCore.lean#L370-L421
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/NonNeg/ContinuityCore.lean#L370-L421

import Definitions.hex_3a.hex_0a.Def_Quantum_QuantumEntropy_Common_TraceNonnegativeLinear
import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
import Definitions.hex_1a.hex_9b.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Approximation
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_21.hex_fd.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_ContinuityCore
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u

theorem SandwichedRenyiRelativeEntropy.rpow_conj_affine_apply_eigenbasis
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ ℋ)
    {P B : ℋ →L[ℂ] ℋ}
    (hP : 0 ≤ P)
    (μ : ι → ℝ)
    (hPb : ∀ k, P (b k) = (μ k : ℂ) • b k)
    (β w d : ℝ) (i : ι) :
    (CFC.rpow P β *
        (((w : ℂ) • B) + ((d : ℂ) • (1 : ℋ →L[ℂ] ℋ))) *
        CFC.rpow P β) (b i) =
      (∑ j : ι,
        (((w : ℂ) *
            ((((μ i) ^ β * (μ j) ^ β : ℝ) : ℂ)) *
            inner ℂ (b j) (B (b i))) • b j)) +
        (((d * ((μ i) ^ β) ^ 2 : ℝ) : ℂ) • b i) := by sorry
