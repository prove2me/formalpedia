-- Prove2me | Theorems.hex_fb.hex_7b.Thm_SandwichedRenyiRelativeEntropy_hasDerivAt_partB
-- name    : SandwichedRenyiRelativeEntropy.hasDerivAt_partB
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:45:03.861708+00:00
-- url     : https://prove2.me/theorems/fb7b47af-ed59-548a-bbbc-5edcd2c4a430
-- title:
--   Sandwiched Renyi Relative Entropy: has Deriv At part B
-- statement:
--   **Part B (proven): the conjugating-power contribution.** Differentiating the
--       `α = 1` slice `α ↦ Re Tr(ρ · σ^{(1−α)/α})` (fixed base `σ`, exponent
--       `(1−α)/α` with derivative `−1` at `α = 1`) gives `−Re Tr(ρ log σ)`.
--
--       Proven from the fixed-base exponent derivative `CFC.hasDerivAt_rpow_exponent`
--       (`CFCDeriv`), the chain rule, and `hasDerivAt_reTrace_mul_left`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/Umegaki/AlphaOneLinear.lean#L139-L160
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/Umegaki/AlphaOneLinear.lean#L139-L160

import Definitions.hex_de.hex_0a.Def_Quantum_QuantumEntropy_SandwichedRenyiNonNeg
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_e5.hex_4e.Def_Quantum_QuantumMechanics_BridgeCertificates
import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ]

theorem SandwichedRenyiRelativeEntropy.hasDerivAt_partB {ρ σ : B ℋ} (hσ : σ ∈ pdSet (ℋ := ℋ)) :
    HasDerivAt (fun α =>
      (Tr ((ρ * CFC.rpow σ ((1 - α) / α) : B ℋ) : L ℋ)).re)
      (-(Tr ((ρ * CFC.log σ : B ℋ) : L ℋ)).re) 1 := by sorry
