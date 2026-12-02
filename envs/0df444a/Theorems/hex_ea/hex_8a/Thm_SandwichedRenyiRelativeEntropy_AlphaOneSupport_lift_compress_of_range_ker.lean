-- Prove2me | Theorems.hex_ea.hex_8a.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_lift_compress_of_range_ker
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.lift_compress_of_range_ker
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:48:14.195556+00:00
-- url     : https://prove2.me/theorems/ea8a1fea-669c-5902-ad88-b91e4ba85dc2
-- title:
--   Alpha One Support: lift compress of range ker
-- statement:
--   Range and kernel conditions give exact extension by zero, without a positivity assumption.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L301-L308
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L301-L308

import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.lift_compress_of_range_ker {A σ : L H}
    (hrange : ∀ x, A x ∈ supportSpace σ) (hker : SupportLE A σ) :
    lift σ (compress σ A) = A := by sorry
