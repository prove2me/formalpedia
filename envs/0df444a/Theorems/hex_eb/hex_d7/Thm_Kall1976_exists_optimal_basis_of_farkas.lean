-- Prove2me | Theorems.hex_eb.hex_d7.Thm_Kall1976_exists_optimal_basis_of_farkas
-- name    : Kall1976.exists_optimal_basis_of_farkas
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T11:31:19.961244+00:00
-- url     : https://prove2.me/theorems/ebd764cf-4867-4e1a-8877-b72f166f2b89
-- title:
--   Existence of an optimal feasible basis under the Farkas conditions
-- statement:
--   Let $A\in\mathbb R^{m\times n}$, $b\in\mathbb R^m$ and $c\in\mathbb R^n$, and consider the standard-form linear program
--   $$
--   \min\{c^\top x : Ax=b,\ x\ge 0\}.
--   $$
--   Assume the two conditions of Kall's Theorem 4:
--
--   1. (feasibility) for every $u\in\mathbb R^m$ with $A^\top u\ge 0$ one has $b^\top u\ge 0$;
--   2. (boundedness) for every $w\in\mathbb R^n$ with $w\ge0$ and $Aw=0$ one has $c^\top w\ge 0$;
--
--   and assume that $A$ has full row rank, in the form that some $m$ columns $a_{\tau(1)},\dots,a_{\tau(m)}$ of $A$ form a nonsingular square matrix.
--
--   Then there is an **optimal feasible basis**: an increasing selection $\tau:\{1,\dots,m\}\to\{1,\dots,n\}$ of columns whose basis matrix $B_\tau=(a_{\tau(1)},\dots,a_{\tau(m)})$ satisfies
--   $$
--   \det B_\tau\neq 0,\qquad B_\tau^{-1}b\ge 0,\qquad c^\top-c_{B}^\top B_\tau^{-1}A\ge 0,
--   $$
--   where $c_B=(c_{\tau(1)},\dots,c_{\tau(m)})$. In words, the basic solution of $B_\tau$ is primal feasible and all reduced costs are nonnegative (simplex optimality criterion).
--
--   This is the fundamental theorem of linear programming in the form used by Kall in the proof of Theorem 8: under Assumption A1, almost every realization of the random program has an optimal feasible basis, so the raw optimality regions cover the support of the parameter.
--
--   **Formalization Note** The basis matrix is `A.submatrix id τ`, the inverse is Mathlib's nonsingular inverse, and the reduced-cost row is written entrywise.
-- source:
--   Kall, Stochastic Linear Programming, Springer 1976, Chapter II §1: Theorem 4 (printed p. 25 / PDF31) for the feasibility/boundedness conditions, Assumption A1 (printed p. 28 / PDF34), and the existence of an optimal feasible basis used in the proof of Theorem 8 (printed pp. 28-29 / PDF34-35); see also Dantzig, Linear Programming and Extensions (1963), simplex optimality criterion.

import Mathlib
open Matrix

namespace Kall1976

theorem exists_optimal_basis_of_farkas {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ)
    (hfeas : ∀ u : Fin m → ℝ,
      (∀ j, 0 ≤ Matrix.mulVec A.transpose u j) → 0 ≤ dotProduct b u)
    (hbdd : ∀ w : Fin n → ℝ, (∀ j, 0 ≤ w j) →
      Matrix.mulVec A w = 0 → 0 ≤ dotProduct c w)
    (hrank : ∃ τ : Fin m → Fin n, (A.submatrix id τ).det ≠ 0) :
    ∃ τ : Fin m → Fin n, StrictMono τ ∧ (A.submatrix id τ).det ≠ 0 ∧
      (∀ i, 0 ≤ Matrix.mulVec (A.submatrix id τ)⁻¹ b i) ∧
      (∀ j, 0 ≤ c j - ∑ k, c (τ k) * ((A.submatrix id τ)⁻¹ * A) k j) := by sorry

end Kall1976
