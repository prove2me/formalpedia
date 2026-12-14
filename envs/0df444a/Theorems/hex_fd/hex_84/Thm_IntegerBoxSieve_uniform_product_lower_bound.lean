-- Prove2me | Theorems.hex_fd.hex_84.Thm_IntegerBoxSieve_uniform_product_lower_bound
-- name    : IntegerBoxSieve.uniform_product_lower_bound
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:19:57.086589+00:00
-- url     : https://prove2.me/theorems/fd84e9f9-58dc-5d07-98a3-e367e6836119
-- title:
--   Uniform positive lower bound for finite products with square-summable losses
-- statement:
--   Let w:N→Q satisfy 0<w(p)≤1 for all p, and let C≥0 satisfy 1−w(p)≤C/p² whenever p>0. There exists δ>0 such that every finite product of w(p) is at least δ.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/IntegerSieveProduct.lean#L90-L126

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Theorems.hex_c5.hex_55.Thm_IntegerBoxSieve_sum_inv_sq_le_of_lt

set_option autoImplicit false

namespace IntegerBoxSieve





/-- Positive local proportions with losses bounded by a reciprocal square
have a uniform positive lower bound for every finite product. -/
theorem uniform_product_lower_bound (w : ℕ → ℚ) (hw : ∀ p, 0 < w p ∧ w p ≤ 1)
    (C : ℚ) (hC : 0 ≤ C) (hloss : ∀ p > 0, 1-w p ≤ C/(p : ℚ)^2) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ S : Finset ℕ, δ ≤ ∏ p ∈ S, w p := by sorry

end IntegerBoxSieve
