-- Prove2me | Theorems.hex_f1.hex_b4.Thm_BrownOzawa41_recover
-- name    : BrownOzawa41.recover
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:28:50.893467+00:00
-- url     : https://prove2.me/theorems/f1b487b4-796c-57bf-a091-01b6cca23454
-- title:
--   Fourier coefficients from the expectation
-- statement:
--   Let $G$ be a group acting on a unital C\*-algebra $A$ by ring automorphisms (`MulSemiringAction`), and let $A[G]$ be the skew group ring (`SkewMonoidAlgebra A G`), i.e. the finite sums $\sum_g a_g u_g$ with $u_g a = (g \cdot a) u_g$. Here $x^\dagger$ (`adj x`) is $\sum_g g \cdot a_{g^{-1}}^* \, u_g$, and $E(x)$ (`expect x`) is the coefficient $a_1$ of $x$ at the identity. For $x \in A[G]$ and $g \in G$: $E(x \cdot u_{g^{-1}}) = a_g$, the $g$-th coefficient of $x$.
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

theorem BrownOzawa41.recover (x : SkewMonoidAlgebra A G) (g : G) :
    expect (x * single g⁻¹ 1) = x.coeff g := by sorry
