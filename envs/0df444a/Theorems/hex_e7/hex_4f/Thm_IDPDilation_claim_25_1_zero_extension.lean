-- Prove2me | Theorems.hex_e7.hex_4f.Thm_IDPDilation_claim_25_1_zero_extension
-- name    : IDPDilation.claim_25_1_zero_extension
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:22:24.152599+00:00
-- url     : https://prove2.me/theorems/e74f1b56-14b3-5742-8904-c1f645a3681c
-- title:
--   Claim 25.1 of [Lig26]: extending basic multipliers by zeros gives $\hat x\le x$
-- statement:
--   Let $B\in\mathbb Z^{p\times n}$ and let $U$ be the submatrix of $B$ formed by the distinct columns $\sigma(1),\dots,\sigma(d)$, so $\sigma$ is injective. Let $x\in\mathbb Z^n_{\ge0}$ and $\tilde z\in\mathbb Z^d_{\ge0}$ satisfy $\pi(x)\ge\tilde z$, that is,
--
--   $$\tilde z_i\le x_{\sigma(i)}\qquad(i\in[d]).$$
--
--   Then there is an $\hat x\in\mathbb Z^n_{\ge0}$, supported on the columns $\sigma(1),\dots,\sigma(d)$, with
--
--   $$\hat x\le x\qquad\text{and}\qquad B\hat x=U\tilde z=\sum_{i\in[d]}\tilde z_i\,B_{\cdot,\sigma(i)} .$$
--
--   This is the last step of Claim 25.1 of [Lig26]. The integer multipliers of the generator $w^{i^*}$ in the basis $U$ are dominated coordinatewise by the basic part of $x$. That domination produces the sub-solution $\hat x\le x$ with $B\hat x=w^{i^*}$, which is then peeled off $x$.
--
--   **Formalization Note** $\hat x$ is the zero extension $\hat x_\kappa=\tilde z_i$ if $\kappa=\sigma(i)$ and $0$ otherwise; nonnegativity is built in by using natural numbers.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix B, p. 34, proof of Claim 25.1: 'Nonnegativity of the terms on the right-hand side and λ_{i*} ≥ n + 1 implies that π(x) ≥ z̃^{i*}. Since the columns of U are present in B, we can extend z̃^{i*} with zeros to a solution x̂ ∈ Z^n_{≥0} to B x̂ = U z̃^{i*} = w^{i*}, which satisfies that x̂ ≤ x.'

import Mathlib

namespace IDPDilation

theorem claim_25_1_zero_extension {p n d : ℕ} (B : Matrix (Fin p) (Fin n) ℤ) (σ : Fin d → Fin n)
    (hσ : Function.Injective σ) (z : Fin d → ℕ) (x : Fin n → ℕ) (hz : ∀ i, z i ≤ x (σ i)) :
    ∃ xh : Fin n → ℕ, (∀ j, xh j ≤ x j) ∧ (∀ j, (∀ i, σ i ≠ j) → xh j = 0) ∧
      ∀ r, ∑ j, B r j * (xh j : ℤ) = ∑ i, B r (σ i) * (z i : ℤ) := by sorry

end IDPDilation
