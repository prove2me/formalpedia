-- Prove2me | Theorems.hex_ff.hex_93.Thm_Kyprianou_Ch10_Draft_a3_0c_monotone_additive_linear
-- name    : Kyprianou.Ch10.Draft.a3_0c_monotone_additive_linear
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T07:26:15.45968+00:00
-- url     : https://prove2.me/theorems/ff930e22-04d0-5e71-80af-fb70de7732ff
-- title:
--   A monotone additive map on the nonnegative reals is linear
-- statement:
--   Let $A : [0,\infty) \to \mathbb{R}$ be additive, $A(x+y) = A(x) + A(y)$, and monotone. Then $A$ is linear: $A(x) = x \cdot A(1)$ for every $x \ge 0$. This is pure real analysis: additivity gives $A(q) = q \cdot A(1)$ on the nonnegative rationals, and monotonicity squeezes the formula to all nonnegative reals by density of the rationals. No continuity hypothesis is needed. This is the step that turns the multiplicative Laplace functional of a branching process into an affine exponential form.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10

/-- A3-0c (Build 9, Phase 1, leaf A3-0): pure real analysis — a monotone
additive `A : ℝ≥0 → ℝ` is linear, `A x = x * A 1`. Proof: `A(q) = q·A(1)`
on `ℚ≥0` (induction for `ℕ`, division for `ℚ≥0`), squeezed to all of `ℝ≥0`
by monotonicity and density of `ℚ` in `ℝ`. No probability content. -/

theorem Kyprianou.Ch10.Draft.a3_0c_monotone_additive_linear
    (A : ℝ≥0 → ℝ) (hadd : ∀ x y : ℝ≥0, A (x + y) = A x + A y)
    (hmono : Monotone A) (x : ℝ≥0) :
    A x = (x : ℝ) * A 1 := by
  sorry
