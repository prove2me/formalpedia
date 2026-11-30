-- Prove2me | Theorems.hex_fa.hex_ff.Thm_QuantumOnePCA369_PauliPCA_lepskii_deterministic_core
-- name    : QuantumOnePCA369.PauliPCA.lepskii_deterministic_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:14:43.461786+00:00
-- url     : https://prove2.me/theorems/faffab5c-0457-5c6c-a9b4-332abcf4ee83
-- title:
--   Lepskii's method on the success event: $\|\hat X_{i_0}-T\|\le12\sqrt{2\beta^2L/M}$ (Lemma 3.2)
-- statement:
--   This is the deterministic core of Lemma 3.2 (Lepskii's method): conditioned on the matrix Bernstein success event, the estimate selected by Algorithm 1 is accurate.
--
--   Let $(E,d)$ be a pseudometric space, $T\in E$ a target, and $\hat X_0,\hat X_1,\dots\in E$ candidate estimates. Let $M,L>0$ and $0<\beta^2_{\min}\le\beta^2\le2^I\beta^2_{\min}$. For $i\ge0$ put $\beta_i^2=2^i\beta^2_{\min}$ and $\mu_i=\sqrt{M\beta_i^2/L}$. Assume:
--
--   1. (success event) for every $i\le I$,
--   $$d(\hat X_i,T)\le\frac{4\mu_iL}{3M}+\sqrt{\frac{2\beta^2L}M}+\frac{\beta^2}{\mu_i};$$
--   2. (Lepskii's rule) $i_0$ is the least index such that $d(\hat X_{i_0},\hat X_i)\le8\sqrt{\beta_i^2L/M}$ for all $i_0<i\le I$.
--
--   Then
--
--   $$d(\hat X_{i_0},T)\ \le\ 12\sqrt{\frac{2\beta^2L}M}.$$
--
--   In Lemma 3.2, $E$ is the space of Hermitian matrices with the spectral norm, $T=\mathbb EX$, and $L=\log(4dI/\delta)$. The constant $12\sqrt2$ improves the paper's $16\sqrt2$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.2 (pp. 7–8): "Using Fact 3.1, it holds with probability at least $1-\delta$ that for all $i$, $\|\hat X_i-\mathbb EX_{i,m}\|_\infty\le\frac{4\mu_i\log(4dI/\delta)}{3M}+\sqrt{\frac{2\beta^2\log(4dI/\delta)}M}+\frac{\beta^2}{\mu_i}$ ... Hence, conditioned on success, $i_0\le i^*$, and another triangle inequality gives $\|\hat X_{i_0}-\mathbb EX_{i,m}\|_\infty\le16\sqrt{\beta^2_{i^*}\log(4dI/\delta)/M}$. If also $\beta^2_{\min}\le\beta^2$, then ... $\beta^2_{i^*}\le2\beta^2$. The claim follows." Algorithm 1 (p. 7).

import Mathlib

namespace QuantumOnePCA369.PauliPCA

theorem lepskii_deterministic_core :
    ∀ {E : Type} [PseudoMetricSpace E] (Xh : ℕ → E) (T : E) (M L bmin b2 : ℝ) (I i0 : ℕ), 0 < M → 0 < L → 0 < bmin → bmin ≤ b2 → b2 ≤ 2 ^ I * bmin → (∀ i, i ≤ I → dist (Xh i) T ≤ 4 * Real.sqrt (M * (2 ^ i * bmin) / L) * L / (3 * M) + Real.sqrt (2 * b2 * L / M) + b2 / Real.sqrt (M * (2 ^ i * bmin) / L)) → (∀ i, i0 < i → i ≤ I → dist (Xh i0) (Xh i) ≤ 8 * Real.sqrt ((2 ^ i * bmin) * L / M)) → (∀ j, j < i0 → ¬ ∀ i, j < i → i ≤ I → dist (Xh j) (Xh i) ≤ 8 * Real.sqrt ((2 ^ i * bmin) * L / M)) → dist (Xh i0) T ≤ 12 * Real.sqrt (2 * b2 * L / M) := by sorry

end QuantumOnePCA369.PauliPCA
