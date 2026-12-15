-- Prove2me | Theorems.hex_df.hex_68.Thm_BrownOzawa41_FourierModel_faithful_iff
-- name    : BrownOzawa41.FourierModel.faithful_iff
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:28:57.920051+00:00
-- url     : https://prove2.me/theorems/df680bbb-a3ba-5592-a07a-f983413f2dd1
-- title:
--   Faithful expectation iff Fourier coefficients determine elements
-- statement:
--   Let $G$ be a group acting on a unital C\*-algebra $A$ by ring automorphisms (`MulSemiringAction`), and let $A[G]$ be the skew group ring (`SkewMonoidAlgebra A G`), i.e. the finite sums $\sum_g a_g u_g$ with $u_g a = (g \cdot a) u_g$. Here $x^\dagger$ (`adj x`) is $\sum_g g \cdot a_{g^{-1}}^* \, u_g$, and $E(x)$ (`expect x`) is the coefficient $a_1$ of $x$ at the identity. `M : FourierModel G A B` is an abstract completion of $A[G]$: a C\*-algebra $B$, a dense-range ring homomorphism $j : A[G] \to B$ with $j(x^\dagger) = j(x)^*$, and continuous linear maps $c_g : B \to A$ (Fourier coefficients) with $c_g(j(x)) = a_g$, the $g$-th coefficient of $x$. Then $E := c_1 : B \to A$. Nothing is assumed about positivity or faithfulness of $E$. $A$ carries its C\*-algebra order (`StarOrderedRing`). Then $E$ is faithful ($E(x^* x) = 0 \Rightarrow x = 0$ for $x \in B$) if and only if an element $x \in B$ with $c_g(x) = 0$ for all $g$ is $0$.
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
variable {B : Type*} [CStarAlgebra B]
open BrownOzawa41.FourierModel
variable (M : FourierModel G A B)
variable [PartialOrder A] [StarOrderedRing A]

theorem BrownOzawa41.FourierModel.faithful_iff :
    (∀ x : B, M.E (star x * x) = 0 → x = 0) ↔
    (∀ x : B, (∀ g, M.c g x = 0) → x = 0) := by sorry
