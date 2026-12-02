-- Prove2me | Theorems.hex_f3.hex_cc.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_re_ne_zero_of_suppLE
-- name    : SandwichedRenyiRelativeEntropy.sandwichedQuasi_re_ne_zero_of_suppLE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:38:44.454786+00:00
-- url     : https://prove2.me/theorems/f3ccc6e6-feab-5044-9386-e604a25c3aa2
-- title:
--   Sandwiched Renyi Relative Entropy: sandwiched Quasi re ne zero of supp LE
-- statement:
--   **Support-overlap ⟹ `Q_α ≠ 0` (α > 1)** at the linear-map endpoint.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/NonNeg/ContinuityCore.lean#L816-L830
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/NonNeg/ContinuityCore.lean#L816-L830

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

theorem SandwichedRenyiRelativeEntropy.sandwichedQuasi_re_ne_zero_of_suppLE
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {α : ℝ} (hα_gt : 1 < α) {ρ σ : L ℋ}
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hsupp : SupportLE ρ σ) (hρ0 : ρ ≠ 0) :
    (sandwichedQuasi α ρ σ).re ≠ 0 := by sorry
