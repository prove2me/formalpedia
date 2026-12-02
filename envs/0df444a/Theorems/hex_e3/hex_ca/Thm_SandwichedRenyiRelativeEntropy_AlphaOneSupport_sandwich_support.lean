-- Prove2me | Theorems.hex_e3.hex_ca.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_sandwich_support
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.sandwich_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:50:36.070098+00:00
-- url     : https://prove2.me/theorems/e3ca3968-348a-5832-8dfb-c2ecb81f7ed0
-- title:
--   Alpha One Support: sandwich support
-- statement:
--   The sandwich remains supported. Zero exponent uses I, not the support projection.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportResiduals.lean#L139-L149
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportResiduals.lean#L139-L149

import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction MeasureTheory
open scoped ComplexOrder NNReal Topology UniformConvergence
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.sandwich_support {ρ σ : L H} (hσ : 0 ≤ σ) (hsupp : SupportLE ρ σ)
    (t : ℝ) : SupportLE (CFC.rpow σ t * ρ * CFC.rpow σ t) σ := by sorry
