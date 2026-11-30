-- Prove2me | Theorems.hex_f5.hex_44.Thm_IDPDilation_theorem_21_shared_bound
-- name    : IDPDilation.theorem_21_shared_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:21.122797+00:00
-- url     : https://prove2.me/theorems/f54455d9-4479-5b28-9fe5-8eccc228c230
-- title:
--   The shared-constraint contribution $Y_Rx_R$ of bounded continuous variables is bounded by $u^*$ (proof of Lig26 Theorem 21)
-- statement:
--   Let $Y_R\in\mathbb R^{k\times n_R}$ and $u_R\in\mathbb R^{n_R}$, and let $u^*\in\mathbb R$ satisfy
--
--   $$\sum_{j}|(Y_R)_{ij}|\,(u_R)_j\le u^*\qquad\text{for every row } i\in[k],$$
--
--   for example $u^*=\max_i\sum_j|(Y_R)_{ij}|(u_R)_j$. Then every $x_R\in\mathbb R^{n_R}$ with $0\le x_R\le u_R$ satisfies
--
--   $$\|Y_Rx_R\|_\infty\le u^* .$$
--
--   In the proof of Theorem 21 of [Lig26], the contribution $y=Y_Rx_R$ of the continuous variables to the $k$ shared constraints becomes a vector of global variables. This bound justifies imposing $-u^*\le y_i\le u^*$, which is encoded as $Vy\le w$ with a ball of radius $u^*$ in the framework of Lemma 18. Since $u^*$ is a sum of products of input numbers, it has polynomial encoding length.
--
--   **Formalization Note** The bound is stated coordinatewise, $|(Y_Rx_R)_i|\le u^*$ for all $i$.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix C, p. 38, proof of Theorem 21: 'We create k variables y ∈ Z^k that represent the contribution Y_R x_R of the fractional variables to the shared constraints. Since 0 ≤ x_R ≤ u_R, we may impose the constraint ‖Y_R x_R‖∞ ≤ u* in (25) for some u* with polynomial encoding length.' (u* = max_i Σ_j |(Y_R)_{ij}| (u_R)_j is an explicit choice.)

import Mathlib

namespace IDPDilation

theorem theorem_21_shared_bound {k nR : ℕ} (Y : Matrix (Fin k) (Fin nR) ℝ) (uR : Fin nR → ℝ)
    (ustar : ℝ) (hustar : ∀ i, ∑ j, |Y i j| * uR j ≤ ustar)
    (x : Fin nR → ℝ) (h0 : 0 ≤ x) (hu : x ≤ uR) :
    ∀ i, |Y.mulVec x i| ≤ ustar := by sorry

end IDPDilation
