-- Prove2me | Theorems.hex_f3.hex_9f.Thm_TrotterError_lemma_H_1
-- name    : TrotterError.lemma_H_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:08:32.441561+00:00
-- url     : https://prove2.me/theorems/f39f39b8-a47b-564d-95d3-5f24d9f906e4
-- title:
--   Lemma H.1 — truncation error ‖H − H_trunc‖ = O((y₀+Γℓ)^{d−1}/ℓ^{α−d−1}) (corrected: α > d+1; shells partition the pairs)
-- statement:
--   Let $d\ge1$, $\alpha>d+1$ and $\Gamma\ge2$. There is $C\ge0$ depending only on $d,\alpha,\Gamma$ such that for every finite $\Lambda\subseteq\mathbb Z^d$, every power-law Hamiltonian $H$ on $\Lambda$ with exponent $\alpha$, every $y_0\ge0$ and integer $\ell\ge1$, with $S(B)=\Lambda\cap\{\|i\|_2\le y_0\}$ and $H_{\rm trunc}=\sum_{\gamma=1}^{\Gamma}H_\gamma$ the shell decomposition (255)-(257) (read as a partition of the pairs $(i,j)$):
--   $$\|H-H_{\rm trunc}\|\le C\,\frac{(y_0+\Gamma\ell)^{d-1}}{\ell^{\alpha-d-1}}.$$
--
--   Differences from the source:
--   - correction: exponent α > d → α > d + 1; reason: counterexample for d < α < d + 1: H_ij = ‖i−j‖^{−α}Z_iZ_j on a large box, ℓ and Γ fixed, y₀ → ∞: the pairs between S(B) and the shells ≥ 2 alone contribute ≍ y₀^{d−1}·y₀^{d+1−α} (all terms commute and are positive on |0…0⟩), which exceeds (y₀+Γℓ)^{d−1}ℓ^{d+1−α}; at α = d + 1 a log y₀ factor appears. For α > d + 1 the sum over depths Σ_r r^{d−α} converges and the bound holds. The Appendix H standing assumption α > 2d (pp. 27, 64) implies α > d + 1, so every use in the paper is covered
--   - correction: (255)-(257): H_1 = Σ_{i,j∈B_ℓ} H_ij, H_γ = Σ_{i,j∈ΔB_γℓ} H_ij + Σ_{i∈ΔB_(γ−1)ℓ, j∈ΔB_γℓ} H_ij, H_Γ = Σ_{i,j∉B_(Γ−2)ℓ} H_ij → the H_γ partition the pairs (`InPart`): the cross-shell sum of (256) takes both orientations (i, j) and (j, i), and H_Γ omits the pairs with both sites in ΔB_(Γ−1)ℓ, which already belong to H_(Γ−1) (to H_1 when Γ = 2); reason: (259) states that H − H_trunc consists exactly of the pairs whose shells differ by at least 2, which holds only for this partition. Read literally, H_(Γ−1) and H_Γ both contain the pairs inside ΔB_(Γ−1)ℓ and no H_γ contains the reversed cross-shell pairs, so with H_ii = Z_i the difference H − H_trunc has norm |ΔB_(Γ−1)ℓ| ≍ ℓ^d (y₀ = 0), above the bound (258) as ℓ → ∞
--   - reading: B an observable with support enclosed in a d-dimensional ball of radius y₀; shells around S(B) → S(B) = the sites of Λ in the closed ball of radius y₀ about the origin; B itself does not enter; reason: p. 64 assumes 'S(B) is a d-dimensional ball of radius y₀ centered on the origin'; with an arbitrary sparse support inside the ball the bound fails (each isolated support point contributes ℓ^{d−α} and there can be ≍ (y₀/ℓ)^d of them)
--   - reading: Γ = O(1), ℓ, Γ positive integers → constant C depending on (d, α, Γ); Γ ≥ 2, ℓ ≥ 1, y₀ ≥ 0; reason: the decomposition has distinct first and last summands (Γ = Υ + 1 ≥ 2 in the application)
--   - generalization: Λ ⊆ R^d a d-dimensional square lattice of n qubits → Λ any finite subset of ℤ^d (one qubit per site); reason: a finite square lattice is such a set; the statement is required for each of them
--   - reading: power-law Hamiltonian H = Σ_{i,j} H_ij with H_ij acting on qubits i, j and ‖H_ij‖ bounded by (228) → `PowerLawHam`: H_ij supported on {i, j}, ‖H_ii‖ ≤ 1, ‖H_ij‖ ≤ ‖i − j‖₂^{−α}, and H_ij† = H_ji; reason: H is a Hamiltonian (Sections 4.2, Appendix H); pairing the terms makes H and every symmetric part of it Hermitian; any Hermitian H of this form can be rewritten with H'_ij = (H_ij + H_ji†)/2, which satisfies the same bounds
-- source:
--   Childs, Su, Tran, Wiebe, Zhu, A Theory of Trotter Error, arXiv:1912.08854v3, Lemma H.1, p. 64

import Definitions.hex_fe.hex_e9.Def_TrotterError_PowerLaw

open scoped Matrix.Norms.L2Operator

namespace TrotterError

/-- **Lemma H.1** (corrected), arXiv:1912.08854v3, p. 64. Let `Λ ⊆ ℤ^d` be a finite
`d`-dimensional lattice of qubits, `H = Σ_{i,j} H_{ij}` a power-law Hamiltonian with exponent
`α > d + 1`, `B` an observable whose support is the ball of radius `y₀` about the origin, and
`H_trunc = Σ_{γ=1}^{Γ} H_γ` the truncated Hamiltonian of the shell decomposition (255)-(257) with
shell width `ℓ`. For fixed `Γ` (the paper's `Γ = O(1)`) there is a constant `C` (depending only on
`d`, `α`, `Γ`) with `‖H − H_trunc‖ ≤ C (y₀ + Γℓ)^{d−1} / ℓ^{α−d−1}` (258) for every such lattice,
Hamiltonian, `y₀ ≥ 0` and integer `ℓ ≥ 1`. -/
theorem lemma_H_1 (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : (d : ℝ) + 1 < α) (Γ : ℕ) (hΓ : 2 ≤ Γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : Finset (Fin d → ℤ)) (Hm : PowerLawHam Λ α) (y₀ : ℝ), 0 ≤ y₀ →
      ∀ ℓ : ℕ, 1 ≤ ℓ →
        ‖Hm.H - Hm.Htrunc y₀ ℓ Γ‖ ≤ C * (y₀ + Γ * ℓ) ^ (d - 1) / (ℓ : ℝ) ^ (α - d - 1) := by sorry

end TrotterError
