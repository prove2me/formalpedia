-- Prove2me | Theorems.hex_f5.hex_d0.Thm_ProperEqExtensive_L56_min_coord_bound
-- name    : ProperEqExtensive.L56.min_coord_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:16:10.64724+00:00
-- url     : https://prove2.me/theorems/f5d0ffcc-055a-5287-bfb7-12a838136c0b
-- title:
--   Minimizers of a coordinate on a bounded real hypersurface have single-exponentially bounded coordinates
-- statement:
--   Let $Q\in\mathbb Z[X_0,X_1,\dots,X_k]$ be a polynomial of total degree at most $4$ whose integer coefficients satisfy $|a_m|<2^\tau$ with $\tau\ge1$. Suppose that the real zero set
--
--   $$
--   Z(Q)=\{x\in\mathbb R^{k+1}:Q(x)=0\}
--   $$
--
--   is nonempty and bounded. Then the first coordinate $x_0$ attains its minimum on $Z(Q)$ at a point all of whose coordinates are small: there is an absolute constant $c$ and a point $x^\ast\in Z(Q)$ with
--
--   1. $x^\ast_0\le y_0$ for every $y\in Z(Q)$, and
--   2. $|x^\ast_i|\le 2^{\tau\,2^{c(k+1)}}$ for every $i=0,\dots,k$.
--
--   This is the critical-point form of the Basu–Roy ball bound in which the squared distance to the origin is replaced by a coordinate function. It is the quantitative real-algebraic input of the proof of Lemma 5.6. If one coordinate $t$ is tied to $x_0$ by an equation $t\,x_0=1$ that holds on all of $Z(Q)$, then the bound on $|t|$ is a doubly exponential lower bound on the minimum of $x_0$. In the proof of Lemma 5.6 this minimum is the smallest $\varepsilon$ for which the fixed-point system has a solution in a given cell.
--
--   **Formalization Note** The polynomial is an `MvPolynomial (Fin (k+1)) ℤ` evaluated at real points through `aeval`. Boundedness of the zero set is a hypothesis with an unspecified real bound $R$; the conclusion does not depend on $R$.
-- source:
--   S. Basu and M.-F. Roy, Bounding the radii of balls meeting every connected component of semi-algebraic sets, J. Symbolic Comput. 45 (2010), arXiv:0911.1340, Section 4 (critical point method); used in the proof of Lemma 5.6 of arXiv:2602.10096v1 (p. 15). Generalizes the platform theorem OptCorrEqEFG.poly_ball_bound.

import Mathlib

namespace ProperEqExtensive.L56

theorem min_coord_bound : ∃ c : ℕ, ∀ (k τ : ℕ) (Q : MvPolynomial (Fin (k + 1)) ℤ),
    1 ≤ τ → Q.totalDegree ≤ 4 → (∀ m, |Q.coeff m| < 2 ^ τ) →
    (∃ x : Fin (k + 1) → ℝ, MvPolynomial.aeval x Q = 0) →
    (∃ R : ℝ, ∀ x : Fin (k + 1) → ℝ, MvPolynomial.aeval x Q = 0 → ∀ i, |x i| ≤ R) →
    ∃ x : Fin (k + 1) → ℝ, MvPolynomial.aeval x Q = 0 ∧
      (∀ y : Fin (k + 1) → ℝ, MvPolynomial.aeval y Q = 0 → x 0 ≤ y 0) ∧
      ∀ i, |x i| ≤ (2 : ℝ) ^ (τ * 2 ^ (c * (k + 1))) := by sorry

end ProperEqExtensive.L56
