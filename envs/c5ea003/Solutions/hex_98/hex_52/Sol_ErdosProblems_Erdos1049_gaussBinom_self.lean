-- Prove2me | solution 1 for ErdosProblems.Erdos1049.gaussBinom_self
-- status  : ACCEPTED   (prove)
-- author  : @willcook
-- created : 2026-09-27T18:21:07.719713+00:00
-- url     : https://prove2.me/submissions/d68a3edc-9cc5-496e-914e-41a2f2197cc4

import Definitions.hex_78.hex_b1.Def_ErdosProblems_Erdos1049_QBinomialUnitIdentity
import Theorems.hex_86.hex_62.Thm_ErdosProblems_Erdos1049_gaussBinom_succ
import Theorems.hex_3c.hex_7d.Thm_ErdosProblems_Erdos1049_gaussBinom_eq_zero_of_lt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Erdős #1049: finite q-binomial algebra for the 2004 small-p unit

Zudilin, Acta Arith. 111 (2004), displays (8)–(11).  After the published
integrality exponent `M` is removed, the second source coefficient is a
unit at `p = 0`.  The new algebra is the finite q-binomial theorem, the
vanishing range for exponents that hit `1`, and the constant term of
`(q^α; q)_n` for `α ≥ 1`.  This module Lean-checks those identities.  It
does not construct the source sums `A(p), B(p)`, does not prove
irrationality of `F(3/2)`, and is not the 2016 Hankel family.

The Gaussian binomial uses the same Pascal recurrence as
`AdelicHeightBridge.zudilinQBinomialPS`, as a ring element rather than a
power series.
-/

open scoped BigOperators
open Finset Polynomial

namespace ErdosProblems.Erdos1049
variable {R : Type*} [CommRing R]

/-! ## q-Pochhammer and Gaussian binomials -/
end ErdosProblems.Erdos1049

variable {R : Type*} [CommRing R]
open ErdosProblems in
open ErdosProblems.Erdos1049 in
theorem solution (q : R) : ∀ n, gaussBinom q n n = 1
  | 0 => rfl
  | n + 1 => by
      rw [gaussBinom_succ, gaussBinom_eq_zero_of_lt q (Nat.lt_succ_self n),
        if_pos le_rfl, solution q n, Nat.sub_self, pow_zero, one_mul,
        zero_add]
