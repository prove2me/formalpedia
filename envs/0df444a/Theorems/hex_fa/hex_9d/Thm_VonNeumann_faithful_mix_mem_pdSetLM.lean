-- Prove2me | Theorems.hex_fa.hex_9d.Thm_VonNeumann_faithful_mix_mem_pdSetLM
-- name    : VonNeumann.faithful_mix_mem_pdSetLM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T03:52:23.741174+00:00
-- url     : https://prove2.me/theorems/fa9d2f0e-5035-551c-b686-26555c95b755
-- title:
--   Von Neumann: faithful mix mem pd Set LM
-- statement:
--   **Full-rank component mixing**: if `ρ ≥ 0`, `c > 0`, and
--   `0 < λ ≤ 1`, then `(1 - λ)ρ + λ cI` is positive definite.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/SSA.lean#L206-L212
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/SSA.lean#L206-L212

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
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]

theorem VonNeumann.faithful_mix_mem_pdSetLM {ρ : L ℋ}
    (hρ : 0 ≤ ρ) {c lam : ℝ} (hc : 0 < c)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    (((1 - lam : ℝ) : ℂ) • ρ + ((lam * c : ℝ) : ℂ) • 1) ∈ pdSetLM := by sorry
