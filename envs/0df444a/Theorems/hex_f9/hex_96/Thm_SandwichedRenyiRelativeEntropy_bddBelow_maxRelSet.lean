-- Prove2me | Theorems.hex_f9.hex_96.Thm_SandwichedRenyiRelativeEntropy_bddBelow_maxRelSet
-- name    : SandwichedRenyiRelativeEntropy.bddBelow_maxRelSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:37:16.255485+00:00
-- url     : https://prove2.me/theorems/f99645f3-c74a-5653-a078-5b16cc58b8f7
-- title:
--   Sandwiched Renyi Relative Entropy: bdd Below max Rel Set
-- statement:
--   `0` is a lower bound of `maxRelSet ρ σ`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/MaxRelativeEntropy/Defs.lean#L35-L36
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/MaxRelativeEntropy/Defs.lean#L35-L36

import Definitions.hex_ed.hex_b0.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Defs
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_c8.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Defs
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ]

theorem SandwichedRenyiRelativeEntropy.bddBelow_maxRelSet (ρ σ : L ℋ) : BddBelow (maxRelSet ρ σ) := by sorry
