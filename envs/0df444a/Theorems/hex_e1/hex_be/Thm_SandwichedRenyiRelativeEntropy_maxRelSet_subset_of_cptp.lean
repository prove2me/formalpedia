-- Prove2me | Theorems.hex_e1.hex_be.Thm_SandwichedRenyiRelativeEntropy_maxRelSet_subset_of_cptp
-- name    : SandwichedRenyiRelativeEntropy.maxRelSet_subset_of_cptp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:37:15.914777+00:00
-- url     : https://prove2.me/theorems/e1be85aa-b549-5d6c-a285-358fafebc17f
-- title:
--   Sandwiched Renyi Relative Entropy: max Rel Set subset of cptp
-- statement:
--   `maxRelSet` is monotone under a positive map: every `λ` working for `ρ ≤ λσ`
--       also works for `Φ ρ ≤ λ Φ σ`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/MaxRelativeEntropy/Defs.lean#L94-L105
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/MaxRelativeEntropy/Defs.lean#L94-L105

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

theorem SandwichedRenyiRelativeEntropy.maxRelSet_subset_of_cptp
    {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : CPTP ℋ 𝒦)
    {ρ σ : L ℋ} :
    maxRelSet ρ σ ⊆ maxRelSet
      (Φ.toFun ρ)
      (Φ.toFun σ) := by sorry
