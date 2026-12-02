-- Prove2me | Theorems.hex_fb.hex_d5.Thm_VonNeumann_strongSubadditivity
-- name    : VonNeumann.strongSubadditivity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T03:52:25.604444+00:00
-- url     : https://prove2.me/theorems/fbd52238-45d7-57c3-a599-da1a81830b88
-- title:
--   Von Neumann: strong Subadditivity
-- statement:
--   **Strong subadditivity of the von Neumann entropy**:
--   for a state `ρ` on `ℋA ⊗ (ℋB ⊗ ℋC)` with faithful
--   (positive-definite) marginals `ρ_A` and `ρ_BC`,
--
--   `S(ρ_ABC) + S(ρ_B) ≤ S(ρ_AB) + S(ρ_BC)`.
--
--   Proof: apply `UmegakiDPI.monotoneNormOnNonNeg` to the CPTP partial
--   trace over `ℋC` with second argument `ρ_A ⊗ ρ_BC`, and expand both sides by
--   `umegakiNorm_state_tensor_marginals`. The marginal `ρ_B` is automatically
--   faithful because it is the partial trace of faithful `ρ_BC`. Extension to
--   general, possibly non-faithful states is `strongSubadditivity_of_state`,
--   proved below by faithful mixing and finite-dimensional entropy continuity.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/SSA.lean#L314-L365
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/SSA.lean#L314-L365

import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_85.hex_b4.Def_Quantum_QuantumEntropy_VonNeumann_StateTensor
import Definitions.hex_56.hex_f5.Def_Quantum_QuantumEntropy_VonNeumann_PartialTraceThirdCPTP
import Definitions.hex_7e.hex_79.Def_Quantum_QuantumEntropy_UmegakiDPI_NonNegLift
import Definitions.hex_22.hex_9b.Def_Quantum_QuantumEntropy_VonNeumann_SSA
set_option autoImplicit true
open VonNeumann
open QuantumState QuantumChannel TensorProduct
open GeneralizedPerspectiveFunction SandwichedRenyiRelativeEntropy
open scoped ComplexOrder Topology
universe u
variable {ℋA ℋB ℋC : Type u} [Qudit ℋA] [Qudit ℋB] [Qudit ℋC]
variable [Nontrivial ℋA] [Nontrivial ℋB] [Nontrivial ℋC]

theorem VonNeumann.strongSubadditivity (ρ : L (ℋA ⊗[ℂ] (ℋB ⊗[ℂ] ℋC)))
    (hρ : 0 ≤ ρ)
    (hTr : Tr ρ = 1)
    (hA : QuantumChannel.traceOutRight ρ ∈ pdSetLM)
    (hBC : QuantumChannel.traceOutLeft ρ ∈ pdSetLM) :
    vonNeumannEntropy ρ +
        vonNeumannEntropy
          (QuantumChannel.traceOutRight (QuantumChannel.traceOutLeft ρ)) ≤
      vonNeumannEntropy (traceOutThird ρ) +
        vonNeumannEntropy (QuantumChannel.traceOutLeft ρ) := by sorry
