-- Prove2me | Theorems.hex_f9.hex_9c.Thm_SandwichedRenyiRelativeEntropy_sInf_maxRelSet_pos
-- name    : SandwichedRenyiRelativeEntropy.sInf_maxRelSet_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:37:15.91478+00:00
-- url     : https://prove2.me/theorems/f99c9f02-fb16-58b1-bea9-859b67394010
-- title:
--   Sandwiched Renyi Relative Entropy: s Inf max Rel Set pos
-- statement:
--   For nonneg `ρ ≠ 0` with `SupportLE ρ σ`, `0 < sInf (maxRelSet ρ σ)`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/MaxRelativeEntropy/Defs.lean#L70-L77
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/MaxRelativeEntropy/Defs.lean#L70-L77

import Definitions.hex_ed.hex_b0.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Defs
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_c8.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Defs
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]

theorem SandwichedRenyiRelativeEntropy.sInf_maxRelSet_pos {ρ σ : L ℋ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hρ0 : ρ ≠ 0)
    (hsupp : SupportLE ρ σ) :
    0 < sInf (maxRelSet ρ σ) := by sorry
