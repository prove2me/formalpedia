-- Prove2me | Theorems.hex_e9.hex_7c.Thm_SubspaceTheorem_norm_bound_mulVec
-- name    : SubspaceTheorem.norm_bound_mulVec
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-11-27T10:13:42.432128+00:00
-- url     : https://prove2.me/theorems/e97c099a-3be1-4ddc-8938-73d8882f9d1e
-- title:
--   Archimedean Norm Bound for Integer Matrix-Vector Products
-- statement:
--   Let $n \ge 1$ be a natural number, let $M \in M_n(\mathbb{R})$, and let $\mathbf{x} = (x_1, \dots, x_n) \in \mathbb{Z}^n$. Then for every index $1 \le i \le n$,
--
--   $$
--   \bigl|(M\mathbf{x})_i\bigr| \;\le\; \Bigl(\sum_{j=1}^n |M_{ij}|\Bigr) \cdot \|\mathbf{x}\|_\infty,
--   $$
--
--   where $\|\mathbf{x}\|_\infty = \max_{1 \le j \le n} |x_j|$ is the supremum norm, formalized as `Finset.univ.sup (fun j => (x j).natAbs)`. This row-sum estimate bridges the row-coefficient norms of linear forms with the size of integer vectors, and is used in the archimedean part of the proof of Schmidt's $p$-adic Subspace Theorem.
--
--   **Formalization Note** The integer vector $\mathbf{x}$ is coerced coordinate-wise to `Fin n → ℝ` before multiplying by $M$. The sup-norm is the natural number `Finset.univ.sup (fun j => (x j).natAbs)` coerced to `ℝ`.
-- source:
--   W. M. Schmidt, Diophantine Approximation, Lecture Notes in Mathematics 785, Springer, 1980, Chapter VI §1; standard linear algebra.

import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

namespace SubspaceTheorem

theorem norm_bound_mulVec
    (n : ℕ) (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℤ) :
    ∀ i : Fin n,
      |M.mulVec (fun j => (x j : ℝ)) i| ≤
        (∑ j : Fin n, |M i j|) *
          ((Finset.univ.sup (fun j => (x j).natAbs) : ℕ) : ℝ) := by sorry

end SubspaceTheorem
