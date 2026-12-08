-- Prove2me | Theorems.hex_e3.hex_35.Thm_KeylQIT_Gaussian_theorem_3_3_2
-- name    : KeylQIT.Gaussian.theorem_3_3_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:20:28.527054+00:00
-- url     : https://prove2.me/theorems/e335589e-0102-5bfa-82da-89d94b549fec
-- title:
--   Theorem 3.3.2 — nonlinear-map test: $A_N-i\sigma_A\not\ge0$ ⇒ entangled; $A_N-\|C_N\|\mathbb 1-i\sigma_A\ge0$ ⇒ separable (corrected: blocks of size $2n$ and $\sigma_A$ for $N\ge1$)
-- statement:
--   Let Alice have the modes $\iota_A$ and Bob the modes $\iota_B$ (finitely many, any number), let $\rho$ be a Gaussian state on $L^2(\mathbb R^{\iota_A})\otimes L^2(\mathbb R^{\iota_B})$ with any mean and correlation matrix $\alpha_0$, and let $\alpha_N=\begin{pmatrix}A_N&C_N\\C_N^T&B_N\end{pmatrix}$, $N\in\mathbb N=\{0,1,2,\dots\}$, be the sequence of (3.67)–(3.68): $A_{N+1}=B_{N+1}=A_N-\mathrm{Re}(X_N)$, $C_{N+1}=-\mathrm{Im}(X_N)$, $X_N=C_N(B_N-i\sigma_B)^{+}C_N^T$ (pseudo inverse) if $\alpha_N-i\sigma\ge0$, and $\alpha_{N+1}=0$ otherwise. Then
--   1. if $A_N-i\sigma_A\not\ge0$ for some $N$, then $\rho$ is not separable;
--   2. if $A_N-\|C_N\|\mathbb 1-i\sigma_A\ge0$ for some $N$, with $\|C_N\|$ the operator norm, then $\rho$ is separable.
--   Both conclusions are stated; termination of the procedure is not claimed.
--
--   Differences from the source:
--   - correction: "a sequence of 2n + 2m × 2n + 2m matrices α_N" with X_N = C_N(B_N − iσ_B)⁻¹C_Nᵀ and the test α_N − iσ ≥ 0, σ = σ_A ⊕ σ_B, for every N → for N ≥ 1 all blocks of α_N are 2n × 2n and the symplectic matrix of the B block is σ_A (in X_N and in the test); at N = 0 the blocks have Bob's size and σ_B; reason: (3.68) itself sets B_{N+1} = A_N − Re(X_N), a 2n × 2n matrix, so for n ≠ m the expressions B_{N+1} − iσ_B and α_{N+1} − iσ are undefined as printed; the symplectic matrix of a 2n-dimensional block is σ_A, and for n = m the two readings coincide (the printed formulas are reproduced exactly when n = m)
--   - reading: pseudo inverse of footnote 6 (AA⁻¹ = A⁻¹A is the projector onto the range of A) → Moore–Penrose inverse M⁺ = (M*M)⁺M* with (M*M)⁺ from the spectral decomposition (0⁻¹ = 0); reason: for the Hermitian B_N − iσ_B the Moore–Penrose inverse has the footnote's property (AA⁻¹ = A⁻¹A = projector onto the range); the footnote's property does not fix A⁻¹ on the kernel, but X_N is the same for every such choice, because the map is only applied when α_N − iσ ≥ 0, which gives range(C_Nᵀ) ⊆ range(B_N − iσ_B); it is the usual inverse when B_N − iσ_B is invertible
--   - encoding: α_{N+1} = 0 → zero blocks (A_{N+1}, B_{N+1}, C_{N+1}) = (0, 0, 0); reason: the same matrix
--   - encoding: ‖C_N‖ operator norm → norm of the continuous linear map ℝ^{cols} → ℝ^{rows} of the real matrix C_N, Euclidean norms; reason: the operator norm on the phase spaces
--   - encoding: d canonical degrees of freedom, H = L²(ℝ^d), phase space ℝ^{2d} with R_{2j−1} = Q_j, R_{2j} = P_j; bipartite V = V_A ⊕ V_B, H = H_A ⊗ H_B → modes as finite types ιA, ιB (any number, including none), L2 ι = L²(ℝ^ι), phase-space index ι × Fin 2 with (j,0) = Q_j, (j,1) = P_j, bipartite modes ιA ⊕ ιB with L²(ℝ^{ιA ⊕ ιB}) = L²(ℝ^{ιA}) ⊗ L²(ℝ^{ιB}); reason: Lean representation of the same objects
--   - encoding: density operator ρ ∈ S(H) → positive bounded operator with Σ_k ⟪b_k, ρ b_k⟫ = 1 in every orthonormal basis; reason: equivalent to positive, trace class, trace one
--   - reading: W(x) = exp(i x·σ·R) with [R_j, R_k] = −iσ_jk (3.57) → (W(x)g)(s) = exp(−iΣ_j(b_j s_j + a_j b_j/2)) g(s + a) for x = (a_j, b_j), i.e. exp(i(a·P − b·Q)) with [Q_j, P_k] = iδ_jk; reason: (3.57) with σ of (3.58) gives [Q_j, P_j] = −i, contradicting [Q_j, P_k] = iδ_jk on the same page; the chosen operators satisfy [Q_j, P_k] = iδ_jk and the Weyl relations (3.60) exactly as printed
--   - reading: "correlation matrix α_0" of a Gaussian state → the matrix α_0 of (3.63) (real symmetric), tr(W(x)ρ) = Σ_k ⟪b_k, W(x)ρ b_k⟫ in every orthonormal basis; reason: (3.63) is the book's definition of a Gaussian state; with W(x) = exp(ix·σ·R) the second moments of (3.61) are σᵀα_0σ instead of α_0; replacing α_0 by σα_0σᵀ conjugates every A_N, C_N by the orthogonal symplectic σ_A ⊕ σ_A (σ_A ⊕ σ_B at N = 0), which leaves both tests unchanged
--   - reading: separable = trace-norm convergent convex sum of product states (footnote 5, extending Definition 2.2.5) → trace-norm closure of the convex hull of product states (published Dependency50.P33.IsSeparable, applied to the matrix of ρ in a product orthonormal basis); reason: the definition used by the source's references [144, 170] for Gaussian states (a separable Gaussian state is in general a continuous mixture of product states); it contains every trace-norm convergent convex sum
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Theorem 3.3.2, p. 40

import Definitions.hex_52.hex_c3.Def_KeylQIT_Gaussian_NonlinearMap

open Complex
open scoped Matrix ComplexOrder

namespace KeylQIT.Gaussian

/-- **Theorem 3.3.2** (Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, Theorem 3.3.2, p. 40). Let `ρ` be a Gaussian state of a bipartite
system (Alice's modes `ιA`, Bob's modes `ιB`, any mean `m`) with correlation matrix `α_0`, and
let `α_N`, `N ∈ ℕ`, be the sequence (3.67)–(3.68) with upper left blocks `A_N = gklcA α₀ N` and
off-diagonal blocks `C_N` of operator norm `‖C_N‖ = gklcCNorm α₀ N`.
1. If `A_N − iσ_A ≱ 0` for some `N`, then `ρ` is not separable.
2. If `A_N − ‖C_N‖ 1 − iσ_A ≥ 0` for some `N`, then `ρ` is separable. -/
theorem theorem_3_3_2 {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA]
    [DecidableEq ιB] (ρ : L2 (ιA ⊕ ιB) →L[ℂ] L2 (ιA ⊕ ιB)) (m : (ιA ⊕ ιB) × Fin 2 → ℝ)
    (α0 : Matrix ((ιA ⊕ ιB) × Fin 2) ((ιA ⊕ ιB) × Fin 2) ℝ) (hρ : IsGaussianState ρ m α0) :
    ((∃ N : ℕ, ¬ (complexify (gklcA α0 N) - I • complexify (sympl ιA)).PosSemidef) →
        ¬ IsSeparable ρ) ∧
      ((∃ N : ℕ, (complexify (gklcA α0 N - gklcCNorm α0 N • (1 : Matrix (ιA × Fin 2) (ιA × Fin 2) ℝ)) -
          I • complexify (sympl ιA)).PosSemidef) → IsSeparable ρ) := by sorry

end KeylQIT.Gaussian
