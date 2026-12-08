-- Prove2me | Theorems.hex_f4.hex_75.Thm_ProductStateApprox_theorem_15
-- name    : ProductStateApprox.theorem_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:58:26.137883+00:00
-- url     : https://prove2.me/theorems/f4751520-83be-532a-9f07-392b753446f2
-- title:
--   Theorem 15 — classical de Finetti without symmetry, error $2k^2\ln|\Sigma|/t$
-- statement:
--   Let $p^{X_1\dots X_n}$ be a probability distribution on $\Sigma^n$ for a finite nonempty set $\Sigma$, $k$ a positive integer and $t$ an integer with $1\le t\le n-k$. Then there is an integer $m\le t$ such that, for $\vec i=(i_1,\dots,i_k)$, $\vec j=(j_1,\dots,j_m)$ random disjoint ordered subsets of $[n]$ and $\vec x\sim p^{X_{\vec j}}$,
--   $$\mathop{\mathbb E}_{\vec j,\vec x}\mathop{\mathbb E}_{\vec i}\big\|p^{X_{\vec i}}_{X_{\vec j}=\vec x}-p^{X_{i_1}}_{X_{\vec j}=\vec x}\otimes\dots\otimes p^{X_{i_k}}_{X_{\vec j}=\vec x}\big\|_1^2\le\frac{2k^2\ln|\Sigma|}{t}.$$
--
--   Differences from the source:
--   - reading: 'a finite set Σ', 'for every integer t ≤ n − k', k → Σ finite and nonempty, 1 ≤ t ≤ n − k and 0 < k; reason: no distribution exists on Σ^n for empty Σ (n ≥ 1); t = 0 divides by zero; k counts the variables of the k-partite marginal
--   - encoding: 'random disjoint ordered subsets', E_{x⃗} → uniform over pairs of injective tuples with disjoint ranges; x⃗ weighted by p^{X_{j⃗}}; values of probability 0 contribute 0; reason: the same expectation
-- source:
--   F. G. S. L. Brandão, A. W. Harrow, Product-state Approximations to Quantum Ground States, arXiv:1310.0017v2, Theorem 15, p. 15

import Mathlib
import Definitions.hex_a3.hex_18.Def_ProductStateApprox_DeFinetti

open Matrix
open scoped ComplexOrder

namespace ProductStateApprox

/-- Theorem 15, Eq. (16), p. 16 (classical de Finetti theorem without symmetry): let `p` be a
probability distribution on `Σ^n` for a finite nonempty set `Σ`, `k` a positive integer and `t` an
integer with `1 ≤ t ≤ n − k`. Then there is an integer `m ≤ t` such that, for `(i⃗, j⃗)` uniformly
random disjoint ordered tuples of lengths `k` and `m` and `x⃗ ∼ p^{X_{j⃗}}`,
`E_{j⃗,x⃗} E_{i⃗} ‖p^{X_{i⃗}}_{X_{j⃗}=x⃗} − p^{X_{i_1}}_{X_{j⃗}=x⃗} ⊗ ⋯ ⊗ p^{X_{i_k}}_{X_{j⃗}=x⃗}‖₁² ≤ 2k² ln|Σ| / t`. -/
theorem theorem_15 {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (p : (Fin n → α) → ℝ) (hp : IsPMF p) (k t : ℕ) (hk : 0 < k) (ht : 1 ≤ t) (htk : t ≤ n - k) :
    ∃ m : ℕ, m ≤ t ∧
      classicalDeFinettiError p k m ≤ 2 * (k : ℝ) ^ 2 * Real.log (Fintype.card α) / t := by sorry

end ProductStateApprox
