-- Prove2me | Theorems.hex_e8.hex_6c.Thm_BrownOzawa41_parseval
-- name    : BrownOzawa41.parseval
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:28:58.037373+00:00
-- url     : https://prove2.me/theorems/e86c3f36-0b59-5277-ac38-b1efd6ac6753
-- title:
--   Parseval formula for the expectation
-- statement:
--   Let $G$ be a group acting on a unital C\*-algebra $A$ by ring automorphisms (`MulSemiringAction`), and let $A[G]$ be the skew group ring (`SkewMonoidAlgebra A G`), i.e. the finite sums $\sum_g a_g u_g$ with $u_g a = (g \cdot a) u_g$. Here $x^\dagger$ (`adj x`) is $\sum_g g \cdot a_{g^{-1}}^* \, u_g$, and $E(x)$ (`expect x`) is the coefficient $a_1$ of $x$ at the identity. For $x = \sum a_g u_g$ and $y = \sum b_g u_g$ in $A[G]$: $E(x y^\dagger) = \sum_{g} a_g b_g^*$ (sum over the support of $x$).
--
--   _Role:_ Section 4.1 (the canonical conditional expectation on a discrete crossed product).
--
--   Source: N. P. Brown and N. Ozawa, *C\*-Algebras and Finite-Dimensional Approximations*, Graduate Studies in Mathematics 88, AMS, 2008, Section 4.1. Lean proof by Rasmus Østergaard, with assistance from ChatGPT.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, AMS, 2008, Section 4.1

import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Definitions.hex_93.hex_9c.Def_BrownOzawa_BrownOzawa41

open BrownOzawa41
open SkewMonoidAlgebra
variable {G A : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]

theorem BrownOzawa41.parseval (x y : SkewMonoidAlgebra A G) :
    expect (x * adj y) = ∑ g ∈ x.support, x.coeff g * star (y.coeff g) := by sorry
