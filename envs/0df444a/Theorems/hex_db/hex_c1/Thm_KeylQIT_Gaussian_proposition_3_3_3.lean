-- Prove2me | Theorems.hex_db.hex_c1.Thm_KeylQIT_Gaussian_proposition_3_3_3
-- name    : KeylQIT.Gaussian.proposition_3_3_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:18:21.580766+00:00
-- url     : https://prove2.me/theorems/dbc1e063-7023-53d1-adf8-64aa70856e84
-- title:
--   Proposition 3.3.3 — a Gaussian state is ppt iff $\alpha+i\tilde\sigma\ge0$ with $\tilde\sigma=(-\sigma_A)\oplus\sigma_B$
-- statement:
--   Let Alice have the modes $\iota_A$ and Bob the modes $\iota_B$ (finitely many, any number), and let $\rho$ be a Gaussian state on $L^2(\mathbb R^{\iota_A})\otimes L^2(\mathbb R^{\iota_B})$ with any mean $m$ and correlation matrix $\alpha$, i.e. $\mathrm{tr}(W(x)\rho)=\exp(i\,m\cdot x-\tfrac14x\cdot\alpha\cdot x)$. Then $\rho$ is ppt (its partial transpose on Alice's factor, $A^T=CA^*C$, is a positive operator) if and only if
--   $$\alpha+i\tilde\sigma\ge0,\qquad\tilde\sigma=\begin{pmatrix}-\sigma_A&0\\0&\sigma_B\end{pmatrix}.$$
--   Both directions are stated.
--
--   Differences from the source:
--   - encoding: d canonical degrees of freedom, H = L²(ℝ^d), phase space ℝ^{2d} with R_{2j−1} = Q_j, R_{2j} = P_j; bipartite V = V_A ⊕ V_B, H = H_A ⊗ H_B → modes as finite types ιA, ιB (any number, including none), L2 ι = L²(ℝ^ι), phase-space index ι × Fin 2 with (j,0) = Q_j, (j,1) = P_j, bipartite modes ιA ⊕ ιB with L²(ℝ^{ιA ⊕ ιB}) = L²(ℝ^{ιA}) ⊗ L²(ℝ^{ιB}); reason: Lean representation of the same objects
--   - encoding: density operator ρ ∈ S(H) → positive bounded operator with Σ_k ⟪b_k, ρ b_k⟫ = 1 in every orthonormal basis; reason: equivalent to positive, trace class, trace one
--   - reading: W(x) = exp(i x·σ·R) with [R_j, R_k] = −iσ_jk (3.57) → (W(x)g)(s) = exp(−iΣ_j(b_j s_j + a_j b_j/2)) g(s + a) for x = (a_j, b_j), i.e. exp(i(a·P − b·Q)) with [Q_j, P_k] = iδ_jk; reason: (3.57) with σ of (3.58) gives [Q_j, P_j] = −i, contradicting [Q_j, P_k] = iδ_jk on the same page; the chosen operators satisfy [Q_j, P_k] = iδ_jk and the Weyl relations (3.60) exactly as printed
--   - reading: "correlation matrix α" of a Gaussian state → the matrix α of (3.63) (real symmetric), tr(W(x)ρ) = Σ_k ⟪b_k, W(x)ρ b_k⟫ in every orthonormal basis; reason: (3.63) is the book's definition of a Gaussian state; with W(x) = exp(ix·σ·R) the second moments of (3.61) are σᵀασ instead of α, and the condition α + iσ̃ ≥ 0 is invariant under α ↦ σασᵀ (σᵀσ̃σ = σ̃), so the statement is the same for either matrix
--   - reading: ppt = (Id ⊗ Θ)ρ ≥ 0 (Definition 2.4.4, transpose on the second factor) → the partial transpose on Alice's factor with A^T = CA*C (p. 40), defined through its matrix elements on product vectors, is a positive operator; reason: Section 3.3 transposes Alice's factor (σ̃ = (−σ_A) ⊕ σ_B); the two partial transposes differ by the full transpose, which preserves positivity
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Proposition 3.3.3, p. 41

import Definitions.hex_65.hex_71.Def_KeylQIT_Gaussian_Basic

open Complex
open scoped Matrix ComplexOrder

namespace KeylQIT.Gaussian

/-- **Proposition 3.3.3** (Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, Proposition 3.3.3, Eq. (3.69), p. 41). A Gaussian state `ρ` of a
bipartite system (Alice's modes `ιA`, Bob's modes `ιB`, any mean `m`) with correlation matrix `α`
is ppt — its partial transpose on Alice's factor is a positive operator — if and only if
`α + iσ̃ ≥ 0` with `σ̃ = (−σ_A) ⊕ σ_B`. -/
theorem proposition_3_3_3 {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA]
    [DecidableEq ιB] (ρ : L2 (ιA ⊕ ιB) →L[ℂ] L2 (ιA ⊕ ιB)) (m : (ιA ⊕ ιB) × Fin 2 → ℝ)
    (α : Matrix ((ιA ⊕ ιB) × Fin 2) ((ιA ⊕ ιB) × Fin 2) ℝ) (hρ : IsGaussianState ρ m α) :
    IsPPT ρ ↔ (complexify α + I • complexify (sigmaTilde ιA ιB)).PosSemidef := by sorry

end KeylQIT.Gaussian
