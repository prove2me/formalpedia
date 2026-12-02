-- Prove2me | Theorems.hex_e5.hex_2f.Thm_SharedOffsetBox_breakpoint_joint_directed_difference_maximum
-- name    : SharedOffsetBox.breakpoint_joint_directed_difference_maximum
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-02T15:01:49.983553+00:00
-- url     : https://prove2.me/theorems/e52f936a-e69a-58b0-bdd4-644e86e76bc3
-- title:
--   A joint linear combination of directed differences attains its shared-offset maximum at a breakpoint
-- statement:
--   Let finitely many directed pairs of coordinates carry arbitrary real coefficients. All differences use the same weight vector and the same offset $t\in[a,b]$. Coordinate $i$ ranges independently in the nonempty interval $[\max(0,l_i-t),\min(1,h_i-t)]$. Aggregate the signed edge coefficients to $c_i$, outgoing minus incoming.
--
--   The exact maximum of the sum of weighted differences is attained by setting every coordinate with $c_i\ge 0$ to its upper endpoint and every other coordinate to its lower endpoint. There is an optimal offset among $a,b$ and the active clipping breakpoints in the interval, namely $h_i-1$ for $c_i\ge0$ and $l_i$ otherwise. The claim includes coincident endpoints, negative edge coefficients and cancellations around cycles.
-- source:
--   Shared-offset directed differences, 29 November 2026, joint box maximum and active breakpoint calculation.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset

theorem SharedOffsetBox.breakpoint_joint_directed_difference_maximum :
  ∀ (n m : ℕ) (src dst : Fin m → Fin n) (weight : Fin m → ℝ) (lo hi : Fin n → ℝ)
    (a b : ℝ), a ≤ b → (∀ t ∈ Set.Icc a b, ∀ i, max 0 (lo i-t) ≤ min 1 (hi i-t)) →
    let c := fun i => ∑ j, ((if src j = i then weight j else 0) - (if dst j = i then weight j else 0))
    let W := fun t i => if 0 ≤ c i then min 1 (hi i-t) else max 0 (lo i-t)
    let θ := fun i => if 0 ≤ c i then hi i-1 else lo i
    ∃ t ∈ Set.Icc a b, (t = a ∨ t = b ∨ ∃ i, t = θ i) ∧
      (∀ i, max 0 (lo i-t) ≤ W t i ∧ W t i ≤ min 1 (hi i-t)) ∧
      (∑ j, weight j*(W t (src j)-W t (dst j))) = ∑ i, c i*W t i ∧
      ∀ s ∈ Set.Icc a b, ∀ w : Fin n → ℝ,
        (∀ i, max 0 (lo i-s) ≤ w i ∧ w i ≤ min 1 (hi i-s)) →
        (∑ j, weight j*(w (src j)-w (dst j))) ≤ ∑ j, weight j*(W t (src j)-W t (dst j)) := by sorry
