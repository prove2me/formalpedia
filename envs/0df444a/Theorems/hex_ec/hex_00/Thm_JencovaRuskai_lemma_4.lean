-- Prove2me | Theorems.hex_ec.hex_00.Thm_JencovaRuskai_lemma_4
-- name    : JencovaRuskai.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:16.205641+00:00
-- url     : https://prove2.me/theorems/ec00aa9a-e430-58b5-88e9-31cddbf65576
-- title:
--   Lemma 4 (corrected: $f$ non-linear on $(0,\infty)$): equality in operator convexity/concavity of a non-linear $f$ forces $A_1=A_2$
-- statement:
--   Let $f:[0,\infty)\to\mathbb R$ be operator convex or operator concave on $[0,\infty)$, and not affine on the open half-line $(0,\infty)$. Let $A_1,A_2$ be density matrices of the same dimension, $\lambda\in(0,1)$ and $A=\lambda A_1+(1-\lambda)A_2$. Then $f(A)=\lambda f(A_1)+(1-\lambda)f(A_2)$ if and only if $A_1=A_2$.
--
--   Differences from the source:
--   - correction: f : [0, ∞) → ℝ a non-linear (not affine) convex or concave operator function on [0, ∞) → f not of the form x ↦ ax + b on (0, ∞); reason: false as printed: f = indicator of {0} (f(0) = 1, f = 0 on (0, ∞)) is operator convex on [0, ∞) (f(X) is the projection onto ker X and ker(μX + (1−μ)Y) = ker X ∩ ker Y) and not affine on [0, ∞), yet A_1 = diag(3/10, 7/10), A_2 = diag(7/10, 3/10) give f(A) = λf(A_1) + (1−λ)f(A_2) = 0 with A_1 ≠ A_2. The proof uses that non-linearity makes f strictly convex (concave) because "any operator concave function is analytic", which holds on (0, ∞) only. Every f non-affine on (0, ∞) satisfies the lemma: f is the sum of its continuous extension from (0, ∞), which is operator convex (concave) and non-affine, and c·1_{0} with c ≥ 0 (≤ 0), and equality forces equality in both parts. Excluded cases: f affine on (0, ∞) with a jump at 0, exactly the counterexample family
--   - encoding: operator convex (concave) function on [0, ∞) → OperatorConvexOnNonneg / OperatorConcaveOnNonneg: the Loewner-order inequality for positive semidefinite matrices of every finite dimension, f applied by cfc; reason: the standard definition of operator convexity on an interval
--   - encoding: M_d (and H_1, H_2, H_3) of dimension ≥ 1 → Matrix n n ℂ over a nonempty finite index type (`[Nonempty n]`); reason: n ≃ Fin d; the same matrices
-- source:
--   Jenčová, Ruskai, A Unified Treatment of Convexity of Relative Entropy and Related Trace Functions, with Conditions for Equality, arXiv:0903.2895v4, Lemma 4, p. 8

import Mathlib
import Definitions.hex_6c.hex_ce.Def_JencovaRuskai_OperatorConvex

set_option autoImplicit false

open Matrix
open scoped ComplexOrder Kronecker

namespace JencovaRuskai

/-- arXiv:0903.2895v4, Lemma 4, p. 8 (PDF 33), with "non-linear" required on the open
half-line `(0, ∞)`. Let `f : [0, ∞) → ℝ` be operator convex or operator concave on `[0, ∞)` and
not affine on `(0, ∞)`. For density matrices `A_1, A_2` and `λ ∈ (0, 1)`, with
`A = λA_1 + (1−λ)A_2`: `f(A) = λ f(A_1) + (1−λ) f(A_2)` if and only if `A_1 = A_2`.
(With "non-linear" only on `[0, ∞)` the statement fails: the indicator of `{0}` is operator
convex on `[0, ∞)`, affine on `(0, ∞)` but not on `[0, ∞)`, and `A_1 = diag(3/10, 7/10)`,
`A_2 = diag(7/10, 3/10)` give equality.) -/
theorem lemma_4 (f : ℝ → ℝ) (hf : OperatorConvexOnNonneg f ∨ OperatorConcaveOnNonneg f)
    (hnonlin : ¬ ∃ a b : ℝ, ∀ x : ℝ, 0 < x → f x = a * x + b)
    {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] (A₁ A₂ : Matrix n n ℂ)
    (h₁ : IsDensityMatrix A₁) (h₂ : IsDensityMatrix A₂) (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    cfc f (μ • A₁ + (1 - μ) • A₂) = μ • cfc f A₁ + (1 - μ) • cfc f A₂ ↔ A₁ = A₂ := by sorry

end JencovaRuskai
