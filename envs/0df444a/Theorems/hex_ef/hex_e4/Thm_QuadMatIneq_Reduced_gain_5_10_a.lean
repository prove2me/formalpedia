-- Prove2me | Theorems.hex_ef.hex_e4.Thm_QuadMatIneq_Reduced_gain_5_10_a
-- name    : QuadMatIneq.Reduced.gain_5_10_a
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:25:22.037689+00:00
-- url     : https://prove2.me/theorems/efe41bb6-44db-5019-97e9-54e1b0b5995e
-- title:
--   Theorem 5.3(a): the explicit gain (5.10) makes (5.5) feasible with $L=KP$
-- statement:
--   Let $\Phi\in\boldsymbol\Pi_{n,T}$ (so $\Phi$ is symmetric, $\Phi_{22}\le 0$, $\Phi\,|\,\Phi_{22}\ge0$ and $\ker\Phi_{22}\subseteq\ker\Phi_{12}$), let $X=[x(0)\ \cdots\ x(T)]\in\mathbb R^{n\times(T+1)}$ and $U_-\in\mathbb R^{m\times T}$ be data, with $X_-$, $X_+$ the first and last $T$ columns of $X$. Put $\Theta=\Phi_{12}+X_+\Phi_{22}$ and $V=\begin{bmatrix}X_-\\ U_-\end{bmatrix}$.
--
--   Let $P>0$ and $\beta\in\mathbb R$ satisfy (5.9a) and (5.9b), set $\Gamma=P-\beta I-[I\ X_+]\Phi[I\ X_+]^\top$ and let
--
--   $$K=\big(U_-(\Phi_{22}+\Theta^\top\Gamma^\dagger\Theta)X_-^\top\big)\big(X_-(\Phi_{22}+\Theta^\top\Gamma^\dagger\Theta)X_-^\top\big)^\dagger\qquad(5.10)$$
--
--   Then $L=KP$ satisfies the LMI (5.5) of Theorem 5.1:
--
--   $$\begin{bmatrix}P-\beta I&0&0&0\\0&-P&-L^\top&0\\0&-L&0&L\\0&0&L^\top&P\end{bmatrix}-\begin{bmatrix}I&X_+\\0&-X_-\\0&-U_-\\0&0\end{bmatrix}\Phi\begin{bmatrix}I&X_+\\0&-X_-\\0&-U_-\\0&0\end{bmatrix}^\top\ge0 .$$
--
--   This is the controller construction in the proof of Theorem 5.3(a): with $L=KP$ feasible for (5.5), Theorem 5.1 shows that $K=LP^{-1}$ is a stabilizing gain for all systems consistent with the data, so the gain is obtained from $P$ by a closed formula.
--
--   **Formalization Note** The gain is `gain510 Φ X Um (Gamma Φ X P β)`; $\dagger$ is the Moore–Penrose pseudo-inverse `pinv`. The statement holds for every real $\beta$.
-- source:
--   H. J. van Waarde, M. K. Camlibel, J. Eising, H. L. Trentelman, Quadratic matrix inequalities with applications to data-based control, arXiv:2203.12959v3, https://arxiv.org/abs/2203.12959v3, pp. 21-22, proof of Theorem 5.3

import Mathlib
import Definitions.hex_b4.hex_79.Def_QuadMatIneq_Reduced_QMI
import Definitions.hex_aa.hex_23.Def_QuadMatIneq_Reduced_Data
open Matrix

namespace QuadMatIneq.Reduced
theorem gain_5_10_a {n m T : ℕ} (Φ : Matrix (Fin n ⊕ Fin T) (Fin n ⊕ Fin T) ℝ)
    (X : Matrix (Fin n) (Fin (T + 1)) ℝ) (Um : Matrix (Fin m) (Fin T) ℝ) (hΦ : InPi Φ)
    (P : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) (hP : P.PosDef)
    (ha : (lmi59a Φ X Um P β).PosSemidef) (hb : (lmi59b Φ X P β).PosSemidef) :
    (lmi55 Φ X Um P (gain510 Φ X Um (Gamma Φ X P β) * P) β).PosSemidef := by sorry
end QuadMatIneq.Reduced
