-- Prove2me | Theorems.hex_f0.hex_21.Thm_ReturnMomentRegion_moment_bounds
-- name    : ReturnMomentRegion.moment_bounds
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:17:37.120343+00:00
-- url     : https://prove2.me/theorems/f021418b-3bd5-55c4-830d-4797e900d08c
-- title:
--   Bounds on the first two moments of a finite distribution on an interval
-- statement:
--   Finite supported probability measures on an interval obey the parabola and chord moment bounds.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/ec71fe062444f6c25c99e01c0ee76bd7bc171ac8/MarkovScattering/ReturnMomentRegion.lean#L13-L28

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

theorem ReturnMomentRegion.moment_bounds {n : ℕ} (a b : ℝ) (w c : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, a ≤ c i ∧ c i ≤ b)
    (hs : ∑ i, w i = 1) :
    let x := ∑ i, w i * c i
    let y := ∑ i, w i * (c i)^2
    a ≤ x ∧ x ≤ b ∧ x^2 ≤ y ∧ y ≤ (a+b)*x-a*b := by sorry
