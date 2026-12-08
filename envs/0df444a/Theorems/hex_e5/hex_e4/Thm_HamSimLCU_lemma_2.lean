-- Prove2me | Theorems.hex_e5.hex_e4.Thm_HamSimLCU_lemma_2
-- name    : HamSimLCU.lemma_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:10.587948+00:00
-- url     : https://prove2.me/theorems/e5e42c91-00f5-55a8-87fe-7aa6dee6027d
-- title:
--   Lemma 2 — the one-ancilla circuit applies $(\kappa U_a+U_b)/(\kappa+1)$ and fails with probability $\le\Delta^2\kappa/(\kappa+1)^2\le4\kappa/(\kappa+1)^2$
-- statement:
--   Let $U_a,U_b$ be unitary, $\Delta=\|U_a-U_b\|$ and $\kappa\ge0$. The circuit $W=(V_\kappa^\dagger\otimes1)(|0\rangle\langle0|\otimes U_a+|1\rangle\langle1|\otimes U_b)(V_\kappa\otimes1)$ of Fig. 1 is unitary. On ancilla outcome $0$ it applies $(\kappa U_a+U_b)/(\kappa+1)$. For every unit $\psi$ its failure probability $\|(\langle1|\otimes1)W(|0\rangle\otimes\psi)\|^2$ is at most $\Delta^2\kappa/(\kappa+1)^2$, and $\Delta^2\kappa/(\kappa+1)^2\le4\kappa/(\kappa+1)^2$.
--
--   Differences from the source:
--   - generalization: U_a, U_b in ℂ^(2^n×2^n) → matrices over any finite index type ι; reason: the n-qubit case is ι = Fin (2^n)
--   - reading: there exists a quantum algorithm implementing an operator proportional to κU_a + U_b with failure probability at most ∆²κ/(κ+1)² → the explicit circuit of the proof (Eq. (2), Fig. 1) is unitary, its outcome-0 block is (κU_a + U_b)/(κ+1), and its outcome-1 probability is at most ∆²κ/(κ+1)² on every unit input; reason: the proof's circuit is the witness; the explicit statement implies the existence claim
-- source:
--   A. M. Childs, N. Wiebe, Hamiltonian Simulation Using Linear Combinations of Unitary Operations, arXiv:1202.5822v1, Lemma 2, p. 2

import Mathlib
import Definitions.hex_64.hex_27.Def_HamSimLCU_Circuits

/-!
# Lemma 2 (arXiv:1202.5822v1, p. 2)

For unitaries `U_a, U_b` with `∆ = ‖U_a − U_b‖` and `κ ≥ 0`, the circuit of Fig. 1,
`W = (V_κ† ⊗ 1)(|0⟩⟨0| ⊗ U_a + |1⟩⟨1| ⊗ U_b)(V_κ ⊗ 1)`, is unitary, applies
`(κU_a + U_b)/(κ+1)` (an operator proportional to `κU_a + U_b`) on ancilla outcome `0`, and fails
(outcome `1`) with probability at most `∆²κ/(κ+1)² ≤ 4κ/(κ+1)²` on every unit input.
-/

namespace HamSimLCU

open Matrix

theorem lemma_2 {ι : Type*} [Fintype ι] [DecidableEq ι] (Ua Ub : Matrix ι ι ℂ)
    (hUa : Ua ∈ Matrix.unitaryGroup ι ℂ) (hUb : Ub ∈ Matrix.unitaryGroup ι ℂ) (κ : ℝ) (hκ : 0 ≤ κ) :
    lemma2Circuit κ Ua Ub ∈ Matrix.unitaryGroup (Fin 2 × ι) ℂ ∧
    block (lemma2Circuit κ Ua Ub) 0 0 = (((κ + 1 : ℝ) : ℂ)⁻¹) • ((κ : ℂ) • Ua + Ub) ∧
    (∀ ψ : ι → ℂ, SparseHamSim.IsUnitVec ψ →
      vnorm (block (lemma2Circuit κ Ua Ub) 1 0 *ᵥ ψ) ^ 2 ≤
        SparseHamSim.opNorm (Ua - Ub) ^ 2 * κ / (κ + 1) ^ 2) ∧
    SparseHamSim.opNorm (Ua - Ub) ^ 2 * κ / (κ + 1) ^ 2 ≤ 4 * κ / (κ + 1) ^ 2 := by sorry

end HamSimLCU
