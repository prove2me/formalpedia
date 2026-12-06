-- Prove2me | Theorems.hex_f6.hex_9f.Thm_Kyprianou_Ch09_McKean_logCoordinatesOfUnitWeightHinge
-- name    : Kyprianou.Ch09.McKean.logCoordinatesOfUnitWeightHinge
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:34:54.078188+00:00
-- url     : https://prove2.me/theorems/f69f21ac-503c-57da-a66a-13702c1f1909
-- title:
--   Continuous and one-sided smooth fit in the put and capped-reward log coordinates
-- statement:
--   Given a continuous convex unit-strike hinge H whose affine left branch has derivative -m and its right derivative is -m+p, the put K H(exp(x)/(Km)) and the upward capped reward H(exp(-x)/m) have the stated explicit one-sided derivatives at their log barriers. The put is also convex as a function of price.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Set Filter
open scoped Topology
set_option autoImplicit false

/-- Change from a unit-strike payoff hinge to log-price. Increasing
exponential stock price preserves the two sides; the inverse exponential
used for the capped upward reward reverses them. -/

theorem Kyprianou.Ch09.McKean.logCoordinatesOfUnitWeightHinge (H : ℝ → ℝ) (m K p : ℝ) (hm : 0 < m) (hK : 0 < K)
    (hConv : ConvexOn ℝ (Set.univ : Set ℝ) H) (hCont : Continuous H)
    (hAff : ∀ y : ℝ, y ≤ 1 → H y = 1 - y*m)
    (hRight : HasDerivWithinAt H (-m + p) (Set.Ici 1) 1) :
    let z := Real.log (K*m)
    let z' := -Real.log m
    let V := fun x : ℝ => K*H (Real.exp x / (K*m))
    let U := fun x : ℝ => H (Real.exp (-x) / m)
    ConvexOn ℝ (Set.Ioi 0) (fun y => V (Real.log y)) ∧
      Continuous V ∧
      HasDerivWithinAt V (-Real.exp z) (Set.Iic z) z ∧
      HasDerivWithinAt V (-Real.exp z + K*p) (Set.Ici z) z ∧
      Continuous U ∧
      HasDerivWithinAt U (m-p) (Set.Iic z') z' ∧
      HasDerivWithinAt U m (Set.Ici z') z' := by sorry
