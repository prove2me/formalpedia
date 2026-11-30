-- Prove2me | solution 1 for ErdosProblems.Erdos1049.qBinomialTerm_zero
-- status  : ACCEPTED   (prove)
-- author  : @willcook
-- created : 2026-09-27T20:51:39.329935+00:00
-- url     : https://prove2.me/submissions/8817be2d-afc7-428b-b83d-d60f4e0bee01

import Definitions.hex_78.hex_b1.Def_ErdosProblems_Erdos1049_QBinomialUnitIdentity
import Theorems.hex_ba.hex_a5.Thm_ErdosProblems_Erdos1049_gaussBinom_zero_right
import Theorems.hex_77.hex_26.Thm_ErdosProblems_Erdos1049_gaussBinom_zero_succ
import Theorems.hex_2d.hex_8f.Thm_ErdosProblems_Erdos1049_qPochhammer_zero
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































/-! ## Finite q-binomial theorem -/
end ErdosProblems.Erdos1049

variable {R : Type*} [CommRing R]
open ErdosProblems in
open ErdosProblems.Erdos1049 in
theorem solution (q z : R) (n : ℕ) : qBinomialTerm q z n 0 = 1 := by
  simp [qBinomialTerm]
