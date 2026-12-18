-- Prove2me | Theorems.hex_dc.hex_a5.Thm_HamSimOptLB_lemma_7
-- name    : HamSimOptLB.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:42:34.747175+00:00
-- url     : https://prove2.me/theorems/dca59786-b34e-569c-8639-6dedc867c095
-- title:
--   Lemma 7 — gate head bound $G+C_{h,1}\ge C_{h,2}K^*-C_{h,3}\lambda_{K^*}^2/\epsilon$
-- statement:
--   There are absolute constants $\epsilon_0>0$ and $C_{h,1},C_{h,2},C_{h,3}>0$ such that the following holds for every $L$, every $\pi/2\ge a_1\ge\dots\ge a_L>0$ and every $\epsilon\in(0,\epsilon_0)$. Let $U_H=e^{-iH}$ be unit-time evolution under $H=\sum_{j=1}^La_j|11\rangle\langle11|_j$ on the $2L$ qubits $(A_j,B_j)$, and let $\mathcal E_H=\sum_rp_r\mathcal E_{H,r}$, where each $\mathcal E_{H,r}$ has a Stinespring dilation with at most $G$ two-qubit gates. If $\tfrac12\|\mathcal U_H(\rho)-\mathcal E_H(\rho)\|_1\le\epsilon$ for all density matrices $\rho$, then every $K^*\in\operatorname{argmin}_{0\le K\le L}(K+\lambda_K^2/\epsilon)$ satisfies
--   $$G+C_{h,1}\ge C_{h,2}K^*-C_{h,3}\frac{\lambda_{K^*}^2}{\epsilon}.\tag{C38}$$
--
--   Differences from the source:
--   - generalization: π/2 ≥ a_1 ≥ … ≥ a_L > 0 (implicitly L ≥ 1) → IsHardCoeff a for every L : ℕ, L = 0 included; reason: at L = 0 the Hamiltonian is 0, λ = 0, K* = 0 and the bound is trivially true; for L ≥ 1 it is the printed statement
--   - encoding: π/2 ≥ a_1 ≥ a_2 ≥ … ≥ a_L > 0 → IsHardCoeff a: Antitone a, ∀ i, 0 < a i, ∀ i, a i ≤ π/2; reason: for an antitone vector a_1 ≤ π/2 is equivalent to every a_i ≤ π/2
--   - encoding: ϵ ∈ (0, ϵ0) for a sufficiently small constant ϵ0 > 0 → ∃ ϵ₀ > 0 quantified before L and a, hypotheses 0 < ϵ and ϵ < ϵ₀; reason: the paper's constants are absolute (ϵ0 = 10^−5 in the proofs)
--   - encoding: E_H = Σ_r p_r E_{H,r}, each E_{H,r}(ρ) = tr_{A_r}(W_r(ρ ⊗ |0⟩⟨0|_{A_r})W_r†) with at most G two-qubit gates and any number of one-qubit gates (C1) → IsGateChannel G E: a finite convex combination of dilationChannel W_r, gates unitaries on 1 or 2 qubits, twoQubitCount W_r ≤ G; reason: the paper's mixture is a finite sum Σ_r p_r; any mixture over a larger index set is approximated by finite ones within any δ > 0, and the bound is continuous in ϵ, so no instance is lost
--   - encoding: ½‖X − Y‖₁ for all density matrices ρ of the system → SparseHamSim.traceDist (½ · sum of singular values) for all ρ with IsDensity ρ (PSD, trace 1); reason: Lean convention; same quantity
--   - encoding: K* ∈ argmin_{0≤K≤L}(K + λ_K²/ϵ) → IsSplitArgmin a ϵ Kstar (Kstar ≤ L and minimal among K ≤ L); reason: same set; every minimiser is quantified
--   - encoding: 1-based coefficients a_1, …, a_L and λ_K = Σ_{j>K} a_j → a : Fin L → ℝ (0-based, a_j = a ⟨j−1, _⟩), tailMass a K = Σ over 0-based i ≥ K; reason: Lean convention; same values
--   - encoding: 2L qubits in pairs (A_j, B_j); U_H = time evolution for unit time under H → labels Fin L × Fin 2 ((j, 0) = A_j, (j, 1) = B_j); U2q a = e^{−i H2q a}; reason: Lean convention; same operator
-- source:
--   A. Zlokapa, R. R. Allen, A. W. Harrow, Optimal Lower Bounds for Hamiltonian Simulation, arXiv:2607.19852v1, Lemma 7, p. 15

import Mathlib
import Definitions.hex_32.hex_58.Def_SparseHamSim_TraceDist
import Definitions.hex_9f.hex_b0.Def_HamSimOptLB_GateModel
import Definitions.hex_22.hex_4b.Def_HamSimOptLB_GateInstances

namespace HamSimOptLB

open SparseHamSim

/-- **Lemma 7** (Gate complexity head lower bound; arXiv:2607.19852v1, Lemma 7, p. 15).
There are absolute constants `ϵ₀ > 0` and `C_{h,1}, C_{h,2}, C_{h,3} > 0` such that: for every `L`,
every `π/2 ≥ a_1 ≥ ⋯ ≥ a_L > 0` and every `ϵ ∈ (0, ϵ₀)`, if `E = ∑_r p_r E_r` is a convex combination
of channels each with a Stinespring dilation using at most `G` two-qubit gates on the `2L` qubits
`(A_j, B_j)`, and `½‖U_H(ρ) − E(ρ)‖₁ ≤ ϵ` for every density matrix `ρ`, where `U_H = e^{−iH}`,
`H = ∑_j a_j |11⟩⟨11|_j`, then every `K* ∈ argmin_{0≤K≤L}(K + λ_K²/ϵ)` satisfies
`G + C_{h,1} ≥ C_{h,2} K* − C_{h,3} λ_{K*}²/ϵ` (Eq. (C38)). -/
theorem lemma_7 :
    ∃ ϵ₀ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ C₃ > (0 : ℝ),
      ∀ (L : ℕ) (a : Fin L → ℝ), IsHardCoeff a →
      ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵ₀ →
      ∀ (G : ℕ) (E : Op (Fin L × Fin 2) → Op (Fin L × Fin 2)), IsGateChannel G E →
      (∀ ρ : Op (Fin L × Fin 2), IsDensity ρ → traceDist (conjBy (U2q a) ρ) (E ρ) ≤ ϵ) →
      ∀ Kstar : ℕ, IsSplitArgmin a ϵ Kstar →
      C₂ * (Kstar : ℝ) - C₃ * tailMass a Kstar ^ 2 / ϵ ≤ (G : ℝ) + C₁ := by sorry

end HamSimOptLB
