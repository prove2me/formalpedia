-- Prove2me | Theorems.hex_3c.hex_7d.Thm_ErdosProblems_Erdos1049_gaussBinom_eq_zero_of_lt
-- name    : ErdosProblems.Erdos1049.gaussBinom_eq_zero_of_lt
-- status  : Proved
-- author  : @willcook
-- created : 2026-09-27T18:19:57.348931+00:00
-- url     : https://prove2.me/theorems/3c7d796c-693d-4fcd-99a4-9276cf2f1357
-- title:
--   Gauss binom eq zero of lt
-- statement:
--   A Gaussian binomial coefficient vanishes whenever its lower index exceeds its upper index.
-- source:
--   Pinned Lean source: https://github.com/wcook04/plectis-erdos-lean/blob/c93c2e4dd86a2e317e0cb650ea244fee1afd59c2/ErdosProblems/Erdos1049/QBinomialUnitIdentity.lean#L91-L98
--   Paper exposition and prior-art bibliography: https://github.com/wcook04/plectis-erdos/blob/551bae6dc6e732cf85172d66323c8d2bc77ba962/paper/1049/erdos-1049-rational-base-lambert.tex#L1252-L1257
--   Correspondence: Erdős #1049 formal source; the rational-base Lambert-series method follows Zudilin, without a novelty or universal rational-base claim.

import Definitions.hex_78.hex_b1.Def_ErdosProblems_Erdos1049_QBinomialUnitIdentity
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


variable {R : Type*} [CommRing R]

/-! ## q-Pochhammer and Gaussian binomials -/

open ErdosProblems.Erdos1049

theorem ErdosProblems.Erdos1049.gaussBinom_eq_zero_of_lt (q : R) : ∀ {n k : ℕ}, n < k → gaussBinom q n k = 0
  := by sorry
