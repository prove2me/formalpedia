-- Prove2me | Theorems.hex_e9.hex_0b.Thm_ProductStateApprox_theorem_8
-- name    : ProductStateApprox.theorem_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:58:14.294656+00:00
-- url     : https://prove2.me/theorems/e90b5a0d-ed22-5342-aded-c6db63e6f2b4
-- title:
--   Theorem 8 — weighted graphs: separable $\sigma$ and product $\phi$ within $14(d^4\ln d\operatorname{tr}[A^2]\|\pi\|_2^2)^{1/8}+\|\pi\|_2^2$
-- statement:
--   Let $G$ be a symmetric $n\times n$ matrix with nonnegative entries summing to one, $\pi_j=\sum_iG_{i,j}$, $A_{i,j}=G_{i,j}/\pi_j$, and
--   $$\varepsilon=14\big(d^4\ln(d)\operatorname{tr}[A^2]\|\pi\|_2^2\big)^{1/8}+\|\pi\|_2^2 .$$
--   Then (11) for every $\rho\in D((\mathbb C^d)^{\otimes n})$ there is a globally separable state $\sigma$ with $\mathbb E_{(i,j)\sim G}\|\rho^{Q_iQ_j}-\sigma^{Q_iQ_j}\|_1=\sum_{i,j}G_{i,j}\|\rho^{Q_iQ_j}-\sigma^{Q_iQ_j}\|_1\le\varepsilon$; and (12) for every Hamiltonian $H=\sum_{i,j}G_{i,j}H_{i,j}$ of Eq. (10) ($H_{i,j}$ Hermitian, acting on the qudits $i,j$, $\|H_{i,j}\|\le1$) there is a product state $|\phi\rangle=|\phi_1\rangle\otimes\dots\otimes|\phi_n\rangle$ with $\operatorname{tr}(H\phi)\le e_0(H)+\varepsilon$. For $i=j$ the summand of (11) is the single-qudit distance $\|\rho^{Q_i}-\sigma^{Q_i}\|_1$ and $H_{i,i}$ acts on qudit $i$.
--
--   Differences from the source:
--   - reading: E_{(i,j)∼G} ‖ρ^{QiQj} − σ^{QiQj}‖₁ when G has diagonal entries → for i = j the summand is ‖ρ^{Qi} − σ^{Qi}‖₁ (the marginal on the set {i, j} = {i}); H_{i,i} acts on qudit i; reason: Eq. (10) allows G_{i,i} > 0 and ρ^{QiQi} is not defined; the proof sets Δ_z(a, a) = 0 in (70), and the single-qudit marginals of σ and ρ agree off the measured set C, whose cost is the 2π(C) term of (76)
--   - encoding: E_{(i,j)∼G} f → Σ_{i,j} G_{i,j} f(i, j); reason: G is the edge distribution (p. 8)
--   - encoding: A_{i,j} = G_{i,j}/π_j → G_{i,j}/π_j with Lean’s x/0 = 0 when π_j = 0; reason: π_j = 0 forces G_{·,j} = 0 (and G_{j,·} = 0 by symmetry), so tr[A²] is the same under any convention
--   - reading: H_{i,j} with ‖H_{i,j}‖ ≤ 1 acting on qudits i, j → H_{i,j} Hermitian with operator norm ‖H_{i,j}‖ ≤ 1, embedded as H_{i,j} ⊗ I; reason: Hamiltonian terms are Hermitian (Eq. (1), Section 1.2)
--   - reading: H given by Eq. (10) → a family H_{i,j} for every ordered pair (i, j), H_{i,j} need not equal H_{j,i}; reason: Eq. (10) sums over all pairs i, j
--   - encoding: σ = Σ_z p_z σ_z with σ_z product states → a finite sum over z : Fin r with a probability vector p and (mixed) local states; reason: in finite dimension Carathéodory makes every mixture of product states a finite one; same set of states
-- source:
--   F. G. S. L. Brandão, A. W. Harrow, Product-state Approximations to Quantum Ground States, arXiv:1310.0017v2, Theorem 8, p. 8

import Mathlib
import Definitions.hex_10.hex_c3.Def_ProductStateApprox_Hamiltonian

open Matrix
open scoped ComplexOrder

namespace ProductStateApprox

/-- Theorem 8, Eqs. (11)–(12), p. 8: let `G` be a symmetric `n × n` matrix with nonnegative entries
summing to one, `π_j = Σ_i G_{i,j}` and `A_{i,j} = G_{i,j}/π_j`, and
`ε = 14 (d⁴ ln d · tr[A²] ‖π‖₂²)^{1/8} + ‖π‖₂²`. Then (11) for every state `ρ` on `(ℂ^d)^{⊗n}`
some globally separable `σ` has `E_{(i,j)∼G} ‖ρ^{Q_iQ_j} − σ^{Q_iQ_j}‖₁ ≤ ε`
(`E_{(i,j)∼G} f = Σ_{i,j} G_{i,j} f(i,j)`; for `i = j` the summand is the single-qudit distance), and
(12) for every Hamiltonian `H = Σ_{i,j} G_{i,j} H_{i,j}` of Eq. (10) (`H_{i,j}` Hermitian on the qudits
`i, j`, `‖H_{i,j}‖ ≤ 1`) some product state `|ϕ⟩ = |ϕ_1⟩ ⊗ ⋯ ⊗ |ϕ_n⟩` has `tr(Hϕ) ≤ e0(H) + ε`. -/
theorem theorem_8 {n d : ℕ} (hd : 0 < d) (G : Matrix (Fin n) (Fin n) ℝ) (hsymm : Gᵀ = G)
    (hnn : ∀ i j, 0 ≤ G i j) (hsum : ∑ i, ∑ j, G i j = 1) :
    (∀ ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ, IsState ρ →
      ∃ σ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ, IsState σ ∧ IsGloballySeparable σ ∧
        ∑ i, ∑ j, G i j * traceNorm (margS (Q := fun _ : Fin n => Fin d) {i, j} ρ -
            margS (Q := fun _ : Fin n => Fin d) {i, j} σ) ≤
          14 * ((d : ℝ) ^ 4 * Real.log d * (walkMatrix G * walkMatrix G).trace *
              ∑ j, piVec G j ^ 2) ^ ((1 : ℝ) / 8) + ∑ j, piVec G j ^ 2) ∧
    (∀ h : ∀ i j : Fin n, Matrix ({v // v ∈ ({i, j} : Finset (Fin n))} → Fin d)
        ({v // v ∈ ({i, j} : Finset (Fin n))} → Fin d) ℂ, (∀ i j, IsTwoLocalTerm (h i j)) →
      ∃ φ : Fin n → Fin d → ℂ, (∀ i, IsUnitVec (φ i)) ∧
        energy (weightedHamiltonian G h) (prodVec φ) ≤ groundEnergy (weightedHamiltonian G h) +
          (14 * ((d : ℝ) ^ 4 * Real.log d * (walkMatrix G * walkMatrix G).trace *
              ∑ j, piVec G j ^ 2) ^ ((1 : ℝ) / 8) + ∑ j, piVec G j ^ 2)) := by sorry

end ProductStateApprox
