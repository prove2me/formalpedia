-- Prove2me | Theorems.hex_f7.hex_d5.Thm_QuantumOnePCA369_PauliPCA_variance_le_second_moment
-- name    : QuantumOnePCA369.PauliPCA.variance_le_second_moment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:01:40.216015+00:00
-- url     : https://prove2.me/theorems/f7d5b21c-4747-5333-8639-a94b040505d4
-- title:
--   Matrix variance $\preceq$ second moment: $\mathbb E(Y-\mathbb EY)^2\preceq\mathbb EY^2$ (proof of Lemma 3.2)
-- statement:
--   Let $Y$ be a random $d\times d$ Hermitian matrix taking finitely many values $Y_\omega$ with probabilities $p_\omega\ge0$, $\sum_\omega p_\omega=1$, and let $\mathbb EY=\sum_\omega p_\omega Y_\omega$. Then, in the Loewner order,
--
--   $$\mathbb E\bigl(Y-\mathbb EY\bigr)^2=\sum_\omega p_\omega\,(Y_\omega-\mathbb EY)^2\ \preceq\ \sum_\omega p_\omega Y_\omega^2=\mathbb EY^2 .$$
--
--   In the proof of Lemma 3.2 this is applied to the clipped samples $Y=\operatorname{clip}_{\mu_i}(X_{i,m})$: their matrix variance is at most their second moment, which bounds the variance parameter of the matrix Bernstein inequality (Fact 3.1).
--
--   **Formalization Note** The Loewner order is `≤` under `open scoped MatrixOrder`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.2 (p. 7): "$\|\mathbb E\sum_m(\operatorname{clip}_{\mu_i}(X_{i,m})-\mathbb E\operatorname{clip}_{\mu_i}(X_{i,m}))^2\|_\infty\le M\|\mathbb E\operatorname{clip}_{\mu_i}(X_{i,m})^2\|_\infty$" (first inequality: variance is dominated by the second moment).

import Mathlib

open scoped Matrix.Norms.L2Operator MatrixOrder

namespace QuantumOnePCA369.PauliPCA

theorem variance_le_second_moment :
    ∀ {d : ℕ} {Ω : Type} [Fintype Ω] (p : Ω → ℝ), (∀ ω, 0 ≤ p ω) → ∑ ω, p ω = 1 → ∀ (Y : Ω → Matrix (Fin d) (Fin d) ℂ), (∀ ω, (Y ω).IsHermitian) → ∑ ω, p ω • ((Y ω - ∑ ω', p ω' • Y ω') * (Y ω - ∑ ω', p ω' • Y ω')) ≤ ∑ ω, p ω • (Y ω * Y ω) := by sorry

end QuantumOnePCA369.PauliPCA
