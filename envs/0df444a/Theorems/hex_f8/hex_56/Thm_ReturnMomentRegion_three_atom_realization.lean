-- Prove2me | Theorems.hex_f8.hex_56.Thm_ReturnMomentRegion_three_atom_realization
-- name    : ReturnMomentRegion.three_atom_realization
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:17:38.873546+00:00
-- url     : https://prove2.me/theorems/f85641e2-40e1-46b7-b9c2-eb17143bbf07
-- title:
--   Every point of the interval moment region has a three-atom realization
-- statement:
--   Every point between the parabola and chord is realized by a probability distribution on the endpoints and its mean.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/ec71fe062444f6c25c99e01c0ee76bd7bc171ac8/MarkovScattering/ReturnMomentRegion.lean#L31-L62

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

theorem ReturnMomentRegion.three_atom_realization (a b x y : ℝ) (hab : a < b)
    (hax : a ≤ x) (hxb : x ≤ b) (hlo : x^2 ≤ y)
    (hhi : y ≤ (a+b)*x-a*b) :
    ∃ p q r : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧
      p+q+r=1 ∧ p*a+q*x+r*b=x ∧ p*a^2+q*x^2+r*b^2=y := by sorry
