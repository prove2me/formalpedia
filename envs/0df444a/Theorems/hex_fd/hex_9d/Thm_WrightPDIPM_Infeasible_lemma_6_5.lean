-- Prove2me | Theorems.hex_fd.hex_9d.Thm_WrightPDIPM_Infeasible_lemma_6_5
-- name    : WrightPDIPM.Infeasible.lemma_6_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-20T15:53:56.500774+00:00
-- url     : https://prove2.me/theorems/fd9d2d21-f914-477e-b50c-9791ede219b7
-- title:
--   Lemma 6.5 — ‖(D^k)⁻¹Δx^k‖, ‖D^kΔs^k‖ ≤ C₂μ_k^{1/2} along Algorithm IPF
-- statement:
--   Let $(x^k,\lambda^k,s^k)$ be the iterates of Algorithm IPF for data $A \in \mathbb{R}^{m\times n}$, $b$, $c$, with parameters $\gamma \in (0,1)$, $\beta \ge 1$, $0 < \sigma_{\min} < \sigma_{\max} \le 0.5$, with search directions $(\Delta x^k,\Delta\lambda^k,\Delta s^k)$ and $\mu_k = (x^k)^{\mathsf T}s^k/n$. Let $D^k = (X^k)^{1/2}(S^k)^{-1/2}$, the diagonal matrix with entries $(x^k_i/s^k_i)^{1/2}$, and let $\|\cdot\|$ be the Euclidean norm. Assume $n \ge 1$, $\Omega \ne \emptyset$ and $(r_b^0,r_c^0) \ne 0$. Then there is a positive constant $C_2$ such that
--
--   $$\|(D^k)^{-1}\Delta x^k\| \le C_2\,\mu_k^{1/2}, \qquad \|D^k\Delta s^k\| \le C_2\,\mu_k^{1/2} \qquad \text{for all } k \ge 0.$$
--
--   The scaled step components are thus of order $\mu_k^{1/2}$ uniformly along the run, which bounds the second-order terms $\Delta x^k_i\Delta s^k_i$ by a multiple of $\mu_k$.
--
--   **Formalization Note** $C_2$ is quantified before $k$ and may depend on the data, the parameters, the run and a solution, not on $k$. $\Omega \ne \emptyset$ (pp. 127, 185; finding F1), $(r_b^0,r_c^0) \ne 0$ (p. 111) and $n \ge 1$ are explicit. The proof gives $C_2 = 2C_1\gamma^{-1/2}\max(\|x^0 - x^*\|, \|s^0 - s^*\|) + n\gamma^{-1/2}$, with $C_1$ from Lemma 6.3.
-- source:
--   Wright, Primal-Dual Interior-Point Methods, SIAM 1997, p. 115, Lemma 6.5 (proof pp. 115–117); D^k from (6.24), p. 115; Ω ≠ ∅ from pp. 127, 185; (r_b⁰, r_c⁰) ≠ 0 from p. 111

import Mathlib
import Definitions.hex_fc.hex_71.Def_WrightPDIPM_Infeasible_IPF

namespace WrightPDIPM.Infeasible

open Filter

/-- Lemma 6.5 (p. 115): along Algorithm IPF, with `Ω ≠ ∅` and an infeasible start, there is a
positive constant `C₂` (independent of `k`) with `‖(Dᵏ)⁻¹Δxᵏ‖ ≤ C₂ μ_k^{1/2}` and
`‖DᵏΔsᵏ‖ ≤ C₂ μ_k^{1/2}` for all `k ≥ 0`, where `Dᵏ = (Xᵏ)^{1/2}(Sᵏ)^{-1/2}`. -/
theorem lemma_6_5 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (γ β σmin σmax : ℝ) (hγ : 0 < γ ∧ γ < 1) (hβ : 1 ≤ β)
    (hσ : 0 < σmin ∧ σmin < σmax ∧ σmax ≤ 0.5)
    (hn : 0 < n)
    (x : ℕ → Fin n → ℝ) (lam : ℕ → Fin m → ℝ) (s : ℕ → Fin n → ℝ) (σ α : ℕ → ℝ)
    (dx : ℕ → Fin n → ℝ) (dlam : ℕ → Fin m → ℝ) (ds : ℕ → Fin n → ℝ)
    (hrun : IsIPFIterates A b c γ β σmin σmax x lam s σ α dx dlam ds)
    (hinf : (rb A b (x 0), rc A c (lam 0) (s 0)) ≠ (0, 0))
    (hΩ : (Omega A b c).Nonempty) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ k,
      norm2 (scaledDx (x k) (s k) (dx k)) ≤ C₂ * Real.sqrt (mu (x k) (s k)) ∧
      norm2 (scaledDs (x k) (s k) (ds k)) ≤ C₂ * Real.sqrt (mu (x k) (s k)) := by sorry

end WrightPDIPM.Infeasible
