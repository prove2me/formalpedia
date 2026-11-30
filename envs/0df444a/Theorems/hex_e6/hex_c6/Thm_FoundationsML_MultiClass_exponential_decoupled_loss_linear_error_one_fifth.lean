-- Prove2me | Theorems.hex_e6.hex_c6.Thm_FoundationsML_MultiClass_exponential_decoupled_loss_linear_error_one_fifth
-- name    : FoundationsML.MultiClass.exponential_decoupled_loss_linear_error_one_fifth
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:16:50.198575+00:00
-- url     : https://prove2.me/theorems/e6c6bb2c-5510-5b57-8004-9fb9baeda2db
-- title:
--   Exponential decoupled loss $-h_y+\sum_z e^{h_z}$ over linear scorers: realizable source, optimal scorer errs with probability $\ge 1/5$ (Long–Servedio, Section 4)
-- statement:
--   This is an instance of the claim of Long and Servedio (*Consistency versus realizable H-consistency for multiclass classification*, ICML 2013, Section 4, p. 4–5) that many decoupled losses of Zhang (2004, Section 4.4.2) are not realizable $\mathcal H$-consistent for linear scoring functions. Here it is made explicit for the first formulation listed by Zhang, $\psi(u)=-u$ and $t(u)=e^u$:
--   $$
--   L_{\exp}(y,h_1(x),\dots,h_k(x))=-h_y(x)+\sum_{z=1}^ke^{h_z(x)} .
--   $$
--   Zhang shows that this loss is consistent over all measurable scoring functions, with the probability model $q_c=e^{f^\ast_c}$.
--
--   **Statement.** There are eight points $x_0,\dots,x_7\in\mathbb R^2$ with labels $s=0,\dots,7$, and probabilities $p_s\ge0$ with $\sum_sp_s=1$, such that:
--
--   1. *(Realizable by linear functions.)* There are $w_0,\dots,w_7\in\mathbb R^2$ with $w_z\cdot x_s<w_s\cdot x_s$ for all $z\neq s$.
--   2. *(The optimal linear scorer errs with probability $\ge1/5$.)* There are $v_0,\dots,v_7\in\mathbb R^2$ minimizing
--   $$
--   \Psi(V)=\sum_sp_s\Big(-v_s\cdot x_s+\sum_ze^{v_z\cdot x_s}\Big)
--   $$
--   over all $V=(v_z)$. Moreover, every classifier $g$ that picks a maximizing score ($v_z\cdot x_s\le v_{g(s)}\cdot x_s$ for all $z$) has error probability
--   $$
--   \sum_{s:\,g(s)\neq s}p_s\ \ge\ \frac15 .
--   $$
-- source:
--   Long and Servedio, Consistency versus Realizable H-Consistency for Multiclass Classification, ICML 2013, http://proceedings.mlr.press/v28/long13.pdf, Section 4, pp. 4-5 (Theorem 10 implies that the decoupled losses of Zhang 2004 Section 4.4.2 are not realizable H-consistent), instantiated for psi(u)=-u, t(u)=e^u (Zhang 2004, JMLR 5, p. 1239) with tau = 1/3

import Mathlib

namespace FoundationsML.MultiClass

theorem exponential_decoupled_loss_linear_error_one_fifth :
    ∃ (x : Fin 8 → Fin 2 → ℝ) (p : Fin 8 → ℝ) (Wt : Fin 8 → Fin 2 → ℝ),
      (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 ∧
      (∀ s z, z ≠ s → ∑ i, Wt z i * x s i < ∑ i, Wt s i * x s i) ∧
      ∃ V : Fin 8 → Fin 2 → ℝ,
        (∀ U : Fin 8 → Fin 2 → ℝ,
          ∑ s, p s * (-(∑ i, V s i * x s i) + ∑ z, Real.exp (∑ i, V z i * x s i)) ≤
            ∑ s, p s * (-(∑ i, U s i * x s i) + ∑ z, Real.exp (∑ i, U z i * x s i))) ∧
        ∀ g : Fin 8 → Fin 8, (∀ s z, ∑ i, V z i * x s i ≤ ∑ i, V (g s) i * x s i) →
          1 / 5 ≤ ∑ s, if g s = s then 0 else p s := by sorry

end FoundationsML.MultiClass
