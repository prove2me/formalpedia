-- Prove2me | Theorems.hex_f1.hex_fd.Thm_VonNeumann_traceOutRight_faithful_mix
-- name    : VonNeumann.traceOutRight_faithful_mix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T03:52:25.645488+00:00
-- url     : https://prove2.me/theorems/f1fdb43b-c5ed-5b46-aac7-e819e1f6509c
-- title:
--   Von Neumann: trace Out Right faithful mix
-- statement:
--   The right partial trace of a faithful identity mixture is again such a
--   mixture; tracing the identity multiplies its coefficient by the dimension of
--   the discarded factor.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/SSA.lean#L243-L253
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/SSA.lean#L243-L253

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
variable {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂]

theorem VonNeumann.traceOutRight_faithful_mix
    (ρ : L (ℋ₁ ⊗[ℂ] ℋ₂)) (c lam : ℝ) :
    QuantumChannel.traceOutRight
        (((1 - lam : ℝ) : ℂ) • ρ + ((lam * c : ℝ) : ℂ) • 1) =
      ((1 - lam : ℝ) : ℂ) • QuantumChannel.traceOutRight ρ +
        ((lam * (c * (Module.finrank ℂ ℋ₂ : ℝ)) : ℝ) : ℂ) • 1 := by sorry
