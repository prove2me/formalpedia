-- Prove2me | Theorems.hex_f9.hex_9c.Thm_CumulantFermion_lemma_3_5
-- name    : CumulantFermion.lemma_3_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:42:31.307504+00:00
-- url     : https://prove2.me/theorems/f99cce58-983b-5d60-a75a-6f0132ae8539
-- title:
--   Lemma 3.5 (corrected: complex $G$) — determinant bound $|\det[g_{\tau_i-\tau_j}(x_i,y_j)\langle u_i,u_j\rangle]|\le2^{2n}$
-- statement:
--   For every finite mode set $\Omega$, Hermitian $h$, $\beta\ge0$, $n\ge1$, modes $x_1..x_n,y_1..y_n$, times $\tau_1..\tau_n\in[0,\beta]$ and unit vectors $u_1..u_n\in\mathbb R^n$, the complex matrix $G_{ij}=g_{\tau_i-\tau_j}(x_i,y_j)\langle u_i,u_j\rangle$ satisfies $|\det G|\le2^{2n}$ (at $\tau_i=\tau_j$ the $\tau\ge0$ branch $g_0$ is used, as in Definition 2).
--
--   Differences from the source:
--   - correction: G ∈ ℝ^{n×n} → G a complex n×n matrix; reason: notation slip: g_τ is complex for complex Hermitian h (the matrix formula of Definition 2), so G is complex; for real h it is real
--   - generalization: Ω = Λ × {↑,↓} for a finite lattice Λ ⊂ ℤ^d, N = |Ω| → any finite mode type Ω, N = Fintype.card Ω; reason: the statement uses no lattice structure; Ω = Λ × {↑,↓} is the special case
--   - encoding: fermionic Fock space with CAR operators ψ_a, ψ_a† on Ω → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2, the mode a placed at position Fintype.equivFin Ω a; reason: every ordering of the modes gives a unitarily equivalent CAR representation; traces, Gibbs expectations and Green's functions are unchanged
-- source:
--   Chen, Rouzé, Chen, Jiang, Scalet, Zhan, Chan, Ying, Tong, Convergence of the Cumulant Expansion and Polynomial-Time Algorithm for Weakly Interacting Fermions, arXiv:2512.12010v2, Lemma 3.5, p. 20

import Definitions.hex_af.hex_3d.Def_CumulantFermion_Green

set_option autoImplicit false

noncomputable section

open Matrix

namespace CumulantFermion

/-- **Lemma 3.5** (the determinant bound). For every `n ≥ 1`, modes `x_1..x_n, y_1..y_n ∈ Ω`, times
`τ_1..τ_n ∈ [0, β]` and unit vectors `u_1..u_n ∈ ℝ^n`, the matrix `G_{ij} = g_{τ_i−τ_j}(x_i, y_j) ⟨u_i, u_j⟩`
(complex; `g_0` at `τ_i = τ_j`) satisfies `|det G| ≤ 2^{2n}` (arXiv:2512.12010v2, Lemma 3.5, p. 20). -/
theorem lemma_3_5 {Ω : Type} [Fintype Ω] [DecidableEq Ω] (h : Matrix Ω Ω ℂ) (hh : h.IsHermitian)
    (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → Ω) (τ : Fin n → ℝ)
    (hτ : ∀ i, τ i ∈ Set.Icc 0 β) (u : Fin n → EuclideanSpace ℝ (Fin n)) (hu : ∀ i, ‖u i‖ = 1) :
    ‖(Matrix.of fun i j => green β h (τ i - τ j) (x i) (y j) * ((inner ℝ (u i) (u j) : ℝ) : ℂ)).det‖
      ≤ 2 ^ (2 * n) := by sorry

end CumulantFermion
