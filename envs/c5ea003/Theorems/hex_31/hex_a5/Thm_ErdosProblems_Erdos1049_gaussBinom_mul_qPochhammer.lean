-- Prove2me | Theorems.hex_31.hex_a5.Thm_ErdosProblems_Erdos1049_gaussBinom_mul_qPochhammer
-- name    : ErdosProblems.Erdos1049.gaussBinom_mul_qPochhammer
-- status  : Proved
-- author  : @willcook
-- created : 2026-09-27T20:51:26.490011+00:00
-- url     : https://prove2.me/theorems/31a5eb31-d4b5-4a70-91bc-88e79e721d6f
-- title:
--   Gauss binom mul q pochhammer
-- statement:
--   For k≤n in the stated commutative ring, the Gaussian binomial coefficient times qPochhammer(q,q,k) equals qPochhammer(q,q^(n−k+1),k).
-- source:
--   Pinned Lean source: https://github.com/wcook04/plectis-erdos-lean/blob/c93c2e4dd86a2e317e0cb650ea244fee1afd59c2/ErdosProblems/Erdos1049/QBinomialUnitIdentity.lean#L393-L401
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































/-! ## Finite q-binomial theorem -/













/-! ## Splitting `(q;q)_{m+k}` and the constant term at the small-p endpoint -/









/-! ## Gaussian binomial times `(q;q)_k` -/

open ErdosProblems.Erdos1049

theorem ErdosProblems.Erdos1049.gaussBinom_mul_qPochhammer (q : R) {n k : ℕ} (h : k ≤ n) :
    gaussBinom q n k * qPochhammer q q k =
      qPochhammer q (q ^ (n - k + 1)) k := by sorry
