-- Prove2me | Theorems.hex_f5.hex_45.Thm_POLY_Matrix_det_mem_of_forall_sub_sum_mem
-- name    : POLY.Matrix.det_mem_of_forall_sub_sum_mem
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T21:01:56.957923+00:00
-- url     : https://prove2.me/theorems/f545c5b4-d0ed-58af-8f9d-01fe4b132e95
-- title:
--   Determinant in an ideal from a column dependence
-- statement:
--   For an (n+1)-square matrix over a commutative ring, if its last column is congruent modulo an ideal I to a fixed linear combination of the first n columns, its determinant belongs to I.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/POLY/Irreducibility/HilbertHensel.lean#L221-L245

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.Ideal.Quotient.Operations

set_option autoImplicit false

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
-/



/-!
# Hensel lifting along a parameter

Algebraic tools for the `𝔭`-adic proof of Hilbert's irreducibility theorem
(`POLY.Irreducibility.HilbertIntegral`).

Let `O` be a commutative ring, `𝔭` a maximal ideal of `O`, `G(t, y) ∈ O[t][y]`, and `r` a simple
root of `G(t₁, y)` modulo `𝔭`. Newton's iteration in the ring `O[u]` with respect to the ideal
`(𝔭, u)` produces a polynomial `B(u)` with `G(t₁ + u, B(u)) ≡ 0` modulo `(𝔭, u)^K`. For
`q ∈ 𝔭` and `s ∈ O` the root `μ` of `G(t₁ + q s, y)` with `μ ≡ r (mod 𝔭)` is therefore congruent
modulo `𝔭^K` to `B(q s) ≡ ∑_{k < K} b_k q^k s^k`, a polynomial of degree less than `K` in `s`.
A matrix whose last column is congruent modulo an ideal to a combination of the other columns
has its determinant in that ideal.

## Main results

* `POLY.Polynomial.exists_sub_mem_and_eval_mem_pow`: Newton's iteration modulo powers of an
  ideal.
* `POLY.Polynomial.sub_mem_pow_of_eval_mem_pow`: uniqueness of a simple root modulo `𝔭^n`.
* `POLY.Polynomial.exists_forall_eval_mem_pow`: Newton's iteration along a parameter.
* `POLY.Polynomial.exists_forall_sub_sum_mem_pow`: the roots of `G(t₁ + q s, y)` in the residue
  class of a simple root of `G(t₁, y)` modulo `𝔭` are congruent modulo `𝔭^K` to the values of a
  polynomial of degree less than `K` in `s`.
* `POLY.Matrix.det_mem_of_forall_sub_sum_mem`: the determinant criterion.
-/


open Polynomial
open scoped Matrix

namespace POLY

namespace Polynomial















end Polynomial

namespace Matrix

/-- **The determinant criterion.** If the last column of a square matrix is congruent modulo an
ideal `I` to a linear combination of the other columns, then its determinant lies in `I`. -/
theorem det_mem_of_forall_sub_sum_mem {A : Type*} [CommRing A] {I : Ideal A} {n : ℕ}
    (M : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) A) (c : Fin n → A)
    (h : ∀ i, M i (Fin.last n) - ∑ j, c j * M i j.castSucc ∈ I) : M.det ∈ I := by sorry

end Matrix

end POLY
