-- Prove2me | Theorems.hex_f4.hex_2b.Thm_SandwichedRenyiRelativeEntropy_hasDerivAt_partA
-- name    : SandwichedRenyiRelativeEntropy.hasDerivAt_partA
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:45:05.2564+00:00
-- url     : https://prove2.me/theorems/f42b100f-a720-5650-a7a6-a8d7a6c71fa2
-- title:
--   Sandwiched Renyi Relative Entropy: has Deriv At part A
-- statement:
--   **Part A** (proven): the outer-power contribution
--       `α ↦ Re Tr(K(α)^α) − Re Tr(K(α))` (with `K(α) = σ^{(1−α)/(2α)} ρ
--         σ^{(1−α)/(2α)}`,
--       whose trace equals `Re Tr(ρ σ^{(1−α)/α})` by cyclicity) has derivative
--       `Re Tr(ρ log ρ)` at `α = 1`.
--
--       Fixed-base FTC + averaging (no Duhamel): `Re Tr(K(α)^α) − Re Tr(K(α))` is the
--       integral of `g(α, s) := Re Tr(K(α)^s log K(α))` over `[1, α]`
--       (`trace_rpow_sub_eq_integral`), so the difference quotient is the average of `g`,
--       which tends to `g(1, 1) = Re Tr(ρ log ρ)` by `tendsto_average_of_continuousAt`
--       and the joint continuity `continuousAt_quasiIntegrand`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/Umegaki/AlphaOneLinear.lean#L341-L422
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/Umegaki/AlphaOneLinear.lean#L341-L422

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

theorem SandwichedRenyiRelativeEntropy.hasDerivAt_partA {ρ σ : B ℋ}
    (hρ : ρ ∈ pdSet (ℋ := ℋ)) (hσ : σ ∈ pdSet (ℋ := ℋ)) :
    HasDerivAt (fun α =>
        (sandwichedQuasi α (ρ : L ℋ) (σ : L ℋ)).re -
        (Tr ((ρ * CFC.rpow σ ((1 - α) / α) : B ℋ) : L ℋ)).re)
      ((Tr ((ρ * CFC.log ρ : B ℋ) : L ℋ)).re) 1 := by sorry
