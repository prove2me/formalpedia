-- Prove2me | Theorems.hex_f3.hex_61.Thm_IDPDilation_proposition_23_support_forcing
-- name    : IDPDilation.proposition_23_support_forcing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:51:32.81007+00:00
-- url     : https://prove2.me/theorems/f3610194-cc6b-55b9-b8da-e0188bc3ee1e
-- title:
--   Proposition 23 of [Lig26]: the moment identity forces $x=x_ie_i$ and $i\mid M$
-- statement:
--   Let $1\le i\le\Gamma$ and $M\ge0$, and let $A\in\mathbb Z^{2\times\Gamma}$ have columns $A_j=[j;\,j^2]$, $j\in[\Gamma]$. Let $x\in\mathbb Z^\Gamma_{\ge0}$ solve
--
--   $$Ax=M\begin{bmatrix}1\\ i\end{bmatrix},\qquad\text{i.e.}\qquad\sum_jj\,x_j=M,\quad\sum_jj^2x_j=Mi,$$
--
--   and suppose that $x$ uses no column $j<i$, i.e. $x_j=0$ for $j<i$. Then
--
--   1. $x_j=0$ for every $j\neq i$, so $x=x_ie_i$;
--   2. $i$ divides $M$, since $M=i\,x_i$.
--
--   This is the combinatorial core of the lower bound of Proposition 23 of [Lig26]. In the proof, solutions using a column $j<i$ are too expensive, because the costs $c_j=L^{\Gamma-j}$ grow steeply. A cheap solution of $Ax=M[1;i]$ is therefore a multiple of $e_i$, which forces $i\mid M$. Doing this for every $i$ forces $\operatorname{lcm}\{1,\dots,\Gamma\}\mid M$.
--
--   **Formalization Note** Columns are 0-indexed (`Fin Γ`), so column $j$ has entries $j+1$ and $(j+1)^2$; $x$ is a vector of natural numbers.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix A, p. 31, proof of Proposition 23 (matrix A with columns A_j = [j; j^2], j ∈ [Γ]): for a solution x ∈ Z^Γ_{≥0} of Ax = M·[1; i] using no column j < i, the identity Σ_j j(j − i) x_j = Σ_j j^2 x_j − i Σ_j j x_j = Mi − iM = 0 has only nonnegative terms, so x is supported on column i and i·x_i = M, whence i divides M.

import Mathlib

namespace IDPDilation

theorem proposition_23_support_forcing (Γ i M : ℕ) (hi1 : 1 ≤ i) (hiΓ : i ≤ Γ) (x : Fin Γ → ℕ)
    (h1 : ∑ j : Fin Γ, ((j : ℕ) + 1) * x j = M)
    (h2 : ∑ j : Fin Γ, ((j : ℕ) + 1) ^ 2 * x j = M * i)
    (hlow : ∀ j : Fin Γ, (j : ℕ) + 1 < i → x j = 0) :
    (∀ j : Fin Γ, (j : ℕ) + 1 ≠ i → x j = 0) ∧ i ∣ M := by sorry

end IDPDilation
