-- Prove2me | Theorems.hex_f6.hex_b7.Thm_QuantumOnePCA369_PauliPCA_clip_sq_loewner
-- name    : QuantumOnePCA369.PauliPCA.clip_sq_loewner
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:16:20.367146+00:00
-- url     : https://prove2.me/theorems/f6b7c80b-6126-5de0-aee4-651d03abc857
-- title:
--   $\mathrm{clip}_\mu(X)^2\preceq X^2$ (proof of Lemma 3.2)
-- statement:
--   For $\mu>0$ let $\operatorname{clip}_\mu(x)=\min\{\mu,\max\{x,-\mu\}\}$, extended spectrally to Hermitian matrices. Then for every Hermitian $X$, in the Loewner order,
--   $$\operatorname{clip}_\mu(X)^2\ \preceq\ X^2 .$$
--
--   In the proof of Lemma 3.2 this bounds the second moment of the clipped samples by that of the raw samples: $\|\mathbb E\operatorname{clip}_{\mu_i}(X)^2\|_\infty\le\|\mathbb EX^2\|_\infty\le\beta^2$. This is the variance input to the matrix Bernstein inequality (Fact 3.1).
--
--   **Formalization Note** The spectral extension is `cfc (clip μ) X`, and the Loewner order is `≤` under `open scoped MatrixOrder`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.2 (p. 7): "$\|\mathbb E\sum_m(\operatorname{clip}_{\mu_i}(X_{i,m})-\mathbb E\operatorname{clip}_{\mu_i}(X_{i,m}))^2\|_\infty\le M\|\mathbb E\operatorname{clip}_{\mu_i}(X_{i,m})^2\|_\infty\le M\beta^2$" (the last step uses $\operatorname{clip}_\mu(X)^2\preceq X^2$).

import Mathlib
import Definitions.hex_1f.hex_47.Def_QuantumOnePCA369_PauliPCA_Lepskii

open scoped Matrix.Norms.L2Operator MatrixOrder

namespace QuantumOnePCA369.PauliPCA

theorem clip_sq_loewner :
    ∀ {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ), X.IsHermitian → ∀ μ : ℝ, 0 < μ →
      cfc (clip μ) X * cfc (clip μ) X ≤ X * X := by sorry

end QuantumOnePCA369.PauliPCA
