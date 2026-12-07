-- Prove2me | Theorems.hex_e5.hex_11.Thm_LeeYangTensors_corollary_3
-- name    : LeeYangTensors.corollary_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:43.333044+00:00
-- url     : https://prove2.me/theorems/e5111edc-62e5-5bbb-bb3e-a29d4ed259eb
-- title:
--   Corollary 3: particle-number-preserving SF Hamiltonians, $e^{-\beta H}\in LY(\min_i e^{\beta\mu^z_i})$
-- statement:
--   Let $H\in SF(n)$, $n\ge1$, be given by Eqs. (53)-(55) on an interaction graph with vertex set $V$, with coefficients satisfying the Suzuki-Fisher conditions, and suppose $H$ is particle number preserving: $HN=NH$ for $N=\sum_{i\in V}|1\rangle\langle1|_i$. Let $\beta\ge0$. Then
--
--   $$
--   e^{-\beta H}\in LY(r),\qquad r=\min_{i\in V}e^{\beta\mu^z_i}. \tag{60}
--   $$
--
--   In particular $r>1$ if all magnetic $Z$-fields are positive ($\mu^z_i>0$ for all $i$) and $\beta>0$.
--
--   So for XXZ-type Hamiltonians the Lee-Yang radius of the thermal state exceeds one, which feeds the circuit results of Section 4.
--
--   **Formalization Note** The Hamiltonian is given together with its Suzuki-Fisher presentation, and $\mu^z_i$ are the coefficients of that presentation; the number of qubits is written $k+1$ so that the minimum is over a nonempty set.
--
--   Differences from the source:
--   - reading: Corollary 3 states no range for β → 0 ≤ β; reason: the proof applies Fact 1, which is stated for β ≥ 0
--   - reading: H ∈ SF(n), r = min over i ∈ V → n = k + 1 ≥ 1 and H given with its SF presentation (G, J, μ) satisfying Definition 2; reason: the minimum over V needs V nonempty; μ^z_i in (60) are the coefficients of the presentation of H
-- source:
--   Wong, Bravyi, Gosset, Liu, Lee-Yang tensors and Hamiltonian complexity, arXiv:2602.03605v1, Corollary 3, Eq. (60), p. 19

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic
import Definitions.hex_71.hex_02.Def_LeeYangTensors_Qubit
import Definitions.hex_1c.hex_bb.Def_LeeYangTensors_Hamiltonians

namespace LeeYangTensors

theorem corollary_3 {k : ℕ} (G : SimpleGraph (Fin (k + 1))) (Jx Jy Jz : Fin (k + 1) → Fin (k + 1) → ℝ)
    (μx μy μz : Fin (k + 1) → ℝ) (hSF : IsSFData G Jx Jy Jz μz)
    (H : QubitMatrix (k + 1)) (hH : H = sfHamiltonian G Jx Jy Jz μx μy μz)
    (hN : H * numberOp (k + 1) = numberOp (k + 1) * H) (β : ℝ) (hβ : 0 ≤ β)
    (r : ℝ) (hr : r = Finset.univ.inf' Finset.univ_nonempty (fun i => Real.exp (β * μz i))) :
    IsLY r (opTensor (expNeg β H)) ∧ ((∀ i, 0 < μz i) → 0 < β → 1 < r) := by sorry

end LeeYangTensors
