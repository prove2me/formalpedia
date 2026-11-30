-- Prove2me | Theorems.hex_e3.hex_82.Thm_QuantumOnePCA369_PauliPCA_lemma42_residual_vector_bound
-- name    : QuantumOnePCA369.PauliPCA.lemma42_residual_vector_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:32:59.661353+00:00
-- url     : https://prove2.me/theorems/e382c35a-7d7e-5852-9905-ac755a41dd73
-- title:
--   Lemma 4.2: $(\lambda\langle v|v\rangle-\mathrm{tr}\,\nu/k-\|\xi\|)\|(I-\Pi)v\|\le(\sqrt{\cdot}+\|\xi\|)\|v\|$
-- statement:
--   Let $\hat\sigma=\lambda|v\rangle\langle v|+\nu+\xi$ be a $d\times d$ Hermitian matrix with $\lambda\ge0$, $\nu\succeq0$ and $\xi$ Hermitian. Let $1\le k<d$, and let $\Pi$ be the orthogonal projection onto a top-$k$ eigenspace of $\hat\sigma$. Then
--
--   $$\Big(\lambda\langle v|v\rangle-\frac{\mathrm{tr}(\nu)}{k}-\|\xi\|_\infty\Big)\,\|(I-\Pi)|v\rangle\|_2\ \le\ \Big(\Big(\frac{\mathrm{tr}(\nu)^2}{k}+2\,\mathrm{tr}(\nu)\|\xi\|_\infty\Big)^{1/2}+\|\xi\|_\infty\Big)\sqrt{\langle v|v\rangle} .$$
--
--   This is the displayed conclusion "That is, ..." in the proof of Lemma 4.2, with the $\|\xi\|_\infty$ from $\lambda_{k+1}(\hat\sigma)$ kept on the left rather than added to the right (moving it to the right gives the paper's $2\|\xi\|_\infty$). It is the quadratic-in-$\|\xi\|_\infty$ estimate: when $\lambda\langle v|v\rangle$ dominates $\mathrm{tr}(\nu)/k+\|\xi\|_\infty$, it bounds $\|(I-\Pi)|v\rangle\|_2^2$ by $\frac{t}{\lambda k}+\frac{k\|\xi\|_\infty^2}{\lambda(\lambda\langle v|v\rangle+t)}$ up to constants.
--
--   **Formalization Note** $\|x\|_2$ is `Real.sqrt (star x ⬝ᵥ x).re`. `IsTopKProj` is the platform's top-$k$ eigenprojection predicate and norms are $L^2$ operator norms. The proof chains the platform theorems `lemma42_eq3_inner_product_bound` and `lemma42_residual_noise_sq_bound`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.2 (p. 14): "... $\le\frac{\mathrm{tr}(\nu)}{k}\|(I-\Pi)|v\rangle\|_2+\Big(\big(\frac{\mathrm{tr}(\nu)^2}{k}+2\,\mathrm{tr}(\nu)\|\xi\|_\infty\big)^{1/2}+2\|\xi\|_\infty\Big)\sqrt{\langle v|v\rangle}$. That is, $\big(\lambda\langle v|v\rangle-\frac{\mathrm{tr}(\nu)}{k}\big)\|(I-\Pi)|v\rangle\|_2\le\Big(\big(\frac{\mathrm{tr}(\nu)^2}{k}+2\,\mathrm{tr}(\nu)\|\xi\|_\infty\big)^{1/2}+2\|\xi\|_\infty\Big)\sqrt{\langle v|v\rangle}$."

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem lemma42_residual_vector_bound :
    ∀ {d : ℕ} (lam : ℝ) (v : Fin d → ℂ) (ν ξ P : Matrix (Fin d) (Fin d) ℂ), 0 ≤ lam → ν.PosSemidef → ξ.IsHermitian → (lam • vecMulVec v (star v) + ν + ξ).IsHermitian → ∀ (k : ℕ), 1 ≤ k → k < d → IsTopKProj (lam • vecMulVec v (star v) + ν + ξ) P k → (lam * (star v ⬝ᵥ v).re - ν.trace.re / k - ‖ξ‖) * Real.sqrt (star ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v)).re ≤ (Real.sqrt (ν.trace.re ^ 2 / k + 2 * ν.trace.re * ‖ξ‖) + ‖ξ‖) * Real.sqrt (star v ⬝ᵥ v).re := by sorry

end QuantumOnePCA369.PauliPCA
