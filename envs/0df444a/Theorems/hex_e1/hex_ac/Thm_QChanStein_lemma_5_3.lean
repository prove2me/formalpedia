-- Prove2me | Theorems.hex_e1.hex_ac.Thm_QChanStein_lemma_5_3
-- name    : QChanStein.lemma_5_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:04.332488+00:00
-- url     : https://prove2.me/theorems/e1acb395-8657-5cdd-be9a-3ede61f864e1
-- title:
--   Lemma 5.3 — tensor amplitude moment bound $\exp[\frac{k(p-1)}{2p}\widetilde D^\infty_p]\le\sum_i\lambda_i^{(p-1)/(2p)}\nu_k(X_i)^{1/p}$
-- statement:
--   **Lemma 5.3 (Tensor amplitude moment bound).** Let $\mathcal N,\mathcal M:A\to B$ be CPTP, $k\ge1$, $N_k=(J^{\mathcal N})^{\otimes k}$, $M_k=(J^{\mathcal M})^{\otimes k}$. Let $\sqrt{N_k}=\sum_iX_i$ be a finite decomposition satisfying $X_iX_i^\dagger\le\lambda_iM_k$ with $\lambda_i>0$. Then for every $p>1$,
--   $$\exp\Big[\frac{k(p-1)}{2p}\widetilde D^\infty_p(\mathcal N\|\mathcal M)\Big]\le\sum_i\lambda_i^{(p-1)/(2p)}\nu_k(X_i)^{1/p}\qquad(5.9),$$
--   where $\nu_k(X)=\|(\operatorname{Tr}_{B^k}XX^\dagger)^{1/2}\|_\infty$ (5.2) and $\widetilde D^\infty_p$ is the regularized sandwiched Rényi channel divergence.
--
--   Differences from the source:
--   - encoding: A, B nonzero finite-dimensional systems → [Nonempty a]; B nonzero follows from trace preservation; reason: excludes only a zero-dimensional input, where no channel or tester is meaningful
--   - encoding: extended values in (−∞, +∞] with −log 0 = +∞ → EReal; β, probabilities in exponents and exp of divergences in [0, ∞] (ENNReal, ENNReal.log 0 = ⊥, EReal.exp); reason: Lean convention; same values
--   - encoding: operators on A^nB^n (A factors first) and J^C = (id_A ⊗ C)(|Γ⟩⟨Γ|) (2.1) → matrices indexed by (Fin n → a) × (Fin n → b); choiAB C is the published choi C (indexed b × a) with its factors swapped; reason: relabelling of the same basis; no instance changes
--   - encoding: channel divergences: sup over pure ψ_RA with R ≃ A (2.10), regularization lim_k = sup_k (2.11) → published stabDiv (references ℂ^{k+1} of every dimension) and regDiv (supremum over n ≥ 1); reason: the paper states that both give the same value (p. 5)
--   - encoding: ν_k(X) = ‖(Tr_{B^k} XX†)^{1/2}‖_∞ (5.2) → nu X = operator norm of msqrt (ptraceB (X Xᴴ)); reason: the ∞-norm is the Euclidean operator norm
--   - generalization: standing Choi support inclusion of Section 5 (C = D_max(N‖M) < ∞) → not a hypothesis; reason: it follows from the other hypotheses: N_k = (Σ_i X_i)(Σ_i X_i)† ≤ |ι| Σ_i X_iX_i† ≤ |ι|(Σ_i λ_i) M_k, and supp of a tensor power is the tensor power of the supports; the statement therefore covers exactly the same instances
--   - encoding: k a positive integer → hypothesis 1 ≤ k; reason: the paper's blocklength k is a positive integer
-- source:
--   arXiv:2609.30268v1, Lemma 5.3, p. 13

import Mathlib
import Definitions.hex_0d.hex_a6.Def_QChanStein_Smoothing

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

namespace QChanStein

open RegChannelRenyi

/-- Lemma 5.3 (Tensor amplitude moment bound), arXiv:2609.30268v1, p. 13. Let
`√N_k = Σ_i X_i` be a finite decomposition with `X_i X_i† ≤ λ_i M_k`, `λ_i > 0`. Then for `p > 1`,
`exp[(k(p−1)/(2p)) D̃^∞_p(N‖M)] ≤ Σ_i λ_i^{(p−1)/(2p)} ν_k(X_i)^{1/p}` (5.9). -/
theorem lemma_5_3 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a]
    (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M)
    (k : ℕ) (hk : 1 ≤ k) {ι : Type} [Fintype ι] (X : ι → Matrix (Idx a b k) (Idx a b k) ℂ)
    (lam : ι → ℝ) (hlam : ∀ i, 0 < lam i) (hsum : ∑ i, X i = msqrt (choiPow N k))
    (hdom : ∀ i, (lam i • choiPow M k - X i * (X i)ᴴ).PosSemidef) (p : ℝ) (hp : 1 < p) :
    EReal.exp ((((k : ℝ) * (p - 1) / (2 * p) : ℝ) : EReal) * regDiv p N M) ≤
      ENNReal.ofReal (∑ i, lam i ^ ((p - 1) / (2 * p)) * nu (X i) ^ (1 / p)) := by sorry

end QChanStein
