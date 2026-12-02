-- Prove2me | Theorems.hex_ff.hex_43.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_compression_invariance
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.compression_invariance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:52:34.418926+00:00
-- url     : https://prove2.me/theorems/ff433400-04f2-57d4-b34b-b78a5decb040
-- title:
--   Alpha One Support: compression invariance
-- statement:
--   Exact compression invariance, including the alpha = 1 branch.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportCompression.lean#L182-L207
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportCompression.lean#L182-L207

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.compression_invariance {ρ σ : L H} [Nontrivial (supportSpace σ)]
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hsupp : SupportLE ρ σ) :
    Tr (compress σ ρ) = Tr ρ ∧
    (∀ α : ℝ, 0 < α →
      sandwichedQuasi α (compress σ ρ) (compress σ σ) = sandwichedQuasi α ρ σ) ∧
    ρ * (CFC.log ρ - CFC.log σ) =
      lift σ (compress σ ρ * (CFC.log (compress σ ρ) - CFC.log (compress σ σ))) ∧
    umegakiNorm (compress σ ρ) (compress σ σ) = umegakiNorm ρ σ := by sorry
