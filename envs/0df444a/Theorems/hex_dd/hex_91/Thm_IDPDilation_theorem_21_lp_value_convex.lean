-- Prove2me | Theorems.hex_dd.hex_91.Thm_IDPDilation_theorem_21_lp_value_convex
-- name    : IDPDilation.theorem_21_lp_value_convex
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:19:03.373527+00:00
-- url     : https://prove2.me/theorems/dd9149d1-e41c-5f57-a5f9-57ec39f0adc4
-- title:
--   The bounded LP value function $g'(y)$ of (26) is never $-\infty$ and has a convex epigraph (proof of Lig26 Theorem 21)
-- statement:
--   Let $X_R\in\mathbb R^{m_R\times n_R}$, $Y_R\in\mathbb R^{k\times n_R}$, $b_R\in\mathbb R^{m_R}$, and $c_R,u_R\in\mathbb R^{n_R}$. For $y\in\mathbb R^k$ consider the parametric bounded linear program (26) of [Lig26],
--
--   $$g'(y)=\inf\{c_R^\top x : X_Rx=b_R,\ Y_Rx=y,\ 0\le x\le u_R,\ x\in\mathbb R^{n_R}\}\in\mathbb R\cup\{\pm\infty\},$$
--
--   with $\inf\emptyset=+\infty$. Then:
--
--   1. $g'(y)>-\infty$ for every $y$, i.e. (26) is either finite or infeasible;
--   2. $g'$ is convex: its epigraph $\{(y,t)\in\mathbb R^k\times\mathbb R : g'(y)\le t\}$ is a convex set.
--
--   In the proof of Theorem 21 of [Lig26], $g'$ models the optimal contribution of the continuous variables of a mixed integer program as a function of their contribution $y=Y_Rx_R$ to the $k$ shared constraints. Its convexity and the dichotomy finite/infeasible are what allow it to be replaced by a finite convex objective $g$ on the global variables $y$ in the framework of Lemma 18.
--
--   **Formalization Note** The value is an infimum in `EReal`; vector inequalities are coordinatewise, and $c_R^\top x$ is `c ⬝ᵥ x`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix C, pp. 38–39, proof of Theorem 21: 'g′(y) = min{c_R^⊤ x_R | X_R x = b_R, Y_R x_R = y, 0 ≤ x_R ≤ u_R, x_R ∈ R^{n_R}} (26) … Since (26) is either finite or infeasible …', and the subsequent construction of a convex finite objective g modelling g′.

import Mathlib

namespace IDPDilation

theorem theorem_21_lp_value_convex {mR k nR : ℕ} (X : Matrix (Fin mR) (Fin nR) ℝ)
    (Y : Matrix (Fin k) (Fin nR) ℝ) (bR : Fin mR → ℝ) (uR c : Fin nR → ℝ) :
    (∀ y : Fin k → ℝ, sInf {v : EReal | ∃ x : Fin nR → ℝ, X.mulVec x = bR ∧ Y.mulVec x = y ∧
        0 ≤ x ∧ x ≤ uR ∧ v = ((c ⬝ᵥ x : ℝ) : EReal)} ≠ ⊥) ∧
    Convex ℝ {q : (Fin k → ℝ) × ℝ | sInf {v : EReal | ∃ x : Fin nR → ℝ, X.mulVec x = bR ∧
        Y.mulVec x = q.1 ∧ 0 ≤ x ∧ x ≤ uR ∧ v = ((c ⬝ᵥ x : ℝ) : EReal)} ≤ (q.2 : EReal)} := by
  sorry

end IDPDilation
