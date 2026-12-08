-- Prove2me | Theorems.hex_f4.hex_86.Thm_TrotterError_lemma_H_2
-- name    : TrotterError.lemma_H_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:09:33.602788+00:00
-- url     : https://prove2.me/theorems/f486b038-d4c3-506f-88fc-aa8764fd5c00
-- title:
--   Lemma H.2 — Σ_{γ₁…γ_{p+1}}‖[H_{γ_{p+1}},…,[H_{γ₂},H_{γ₁}]]‖ = O((y₀+Γℓ)^{d−1}ℓ) (corrected: p ≥ 1; shells partition the pairs)
-- statement:
--   Let $d\ge1$, $\alpha>d$, $p\ge1$ and $\Gamma\ge2$. There is $C\ge0$ depending only on $d,\alpha,p,\Gamma$ such that for every finite $\Lambda\subseteq\mathbb Z^d$, power-law Hamiltonian $H$ on $\Lambda$ with exponent $\alpha$, $y_0\ge0$ and integer $\ell\ge1$, with the shell decomposition $H_1,\dots,H_\Gamma$ of Lemma H.1:
--   $$\sum_{\gamma_1,\dots,\gamma_{p+1}=1}^{\Gamma}\big\|[H_{\gamma_{p+1}},\dots,[H_{\gamma_2},H_{\gamma_1}]]\big\|\le C(y_0+\Gamma\ell)^{d-1}\ell.$$
--
--   Differences from the source:
--   - correction: every order p (p is the order of the formula, unrestricted in the lemma) → p ≥ 1; reason: boundary convention: at p = 0 the left side is Σ_γ‖H_γ‖ ≥ ‖H_1‖, which is ≍ y₀^d for H_ii = Z_i, above C(y₀+Γℓ)^{d−1}ℓ as y₀ → ∞; the lemma is applied to pth-order formulas, p ≥ 1 (Section 4.2)
--   - reading: (255)-(257): H_1 = Σ_{i,j∈B_ℓ} H_ij, H_γ = Σ_{i,j∈ΔB_γℓ} H_ij + Σ_{i∈ΔB_(γ−1)ℓ, j∈ΔB_γℓ} H_ij, H_Γ = Σ_{i,j∉B_(Γ−2)ℓ} H_ij → the H_γ partition the pairs (`InPart`): the cross-shell sum of (256) takes both orientations (i, j) and (j, i), and H_Γ omits the pairs with both sites in ΔB_(Γ−1)ℓ, which already belong to H_(Γ−1) (to H_1 when Γ = 2); reason: the same definition as in Lemma H.1, where it is needed for (259); with it every pair of sites lies in exactly one H_γ or in H − H_trunc. The bound here holds with the printed α > d and every Γ ≥ 2: nonzero nested commutators start from a term touching a shell 1, …, Γ−1 site outside the ball, whose number is O((y₀+Γℓ)^{d−1}ℓ), and the induced 1-norm of H is O(1) for α > d
--   - reading: B an observable with support enclosed in a ball of radius y₀; Γ = O(1) → S(B) = the sites of Λ in the closed ball of radius y₀ about the origin; C depends on (d, α, p, Γ); Γ ≥ 2, ℓ ≥ 1, y₀ ≥ 0; reason: as in Lemma H.1 (p. 64 takes S(B) to be the ball)
--   - generalization: Λ ⊆ R^d a d-dimensional square lattice of n qubits → Λ any finite subset of ℤ^d (one qubit per site); reason: a finite square lattice is such a set; the statement is required for each of them
--   - reading: power-law Hamiltonian H = Σ_{i,j} H_ij with H_ij acting on qubits i, j and ‖H_ij‖ bounded by (228) → `PowerLawHam`: H_ij supported on {i, j}, ‖H_ii‖ ≤ 1, ‖H_ij‖ ≤ ‖i − j‖₂^{−α}, and H_ij† = H_ji; reason: H is a Hamiltonian (Sections 4.2, Appendix H); pairing the terms makes H and every symmetric part of it Hermitian; any Hermitian H of this form can be rewritten with H'_ij = (H_ij + H_ji†)/2, which satisfies the same bounds
-- source:
--   Childs, Su, Tran, Wiebe, Zhu, A Theory of Trotter Error, arXiv:1912.08854v3, Lemma H.2, p. 65

import Definitions.hex_fe.hex_e9.Def_TrotterError_PowerLaw

open scoped Matrix.Norms.L2Operator

namespace TrotterError

/-- **Lemma H.2** (corrected), arXiv:1912.08854v3, p. 65. In the setting of Lemma H.1 (power-law
Hamiltonian with exponent `α > d` on a finite lattice `Λ ⊆ ℤ^d`, observable supported on the ball
of radius `y₀` about the origin, shell decomposition `H_1, …, H_Γ` of width `ℓ`), for fixed `Γ`
and order `p ≥ 1` there is a constant `C` (depending only on `d`, `α`, `p`, `Γ`) with
`Σ_{γ_1,…,γ_{p+1}=1}^{Γ} ‖[H_{γ_{p+1}}, …, [H_{γ_2}, H_{γ_1}]]‖ ≤ C (y₀ + Γℓ)^{d−1} ℓ` (266). -/
theorem lemma_H_2 (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : (d : ℝ) < α) (p : ℕ) (hp : 1 ≤ p)
    (Γ : ℕ) (hΓ : 2 ≤ Γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : Finset (Fin d → ℤ)) (Hm : PowerLawHam Λ α) (y₀ : ℝ), 0 ≤ y₀ →
      ∀ ℓ : ℕ, 1 ≤ ℓ →
        alphaTilde p (Hm.truncPart y₀ ℓ Γ) ≤ C * (y₀ + Γ * ℓ) ^ (d - 1) * ℓ := by sorry

end TrotterError
