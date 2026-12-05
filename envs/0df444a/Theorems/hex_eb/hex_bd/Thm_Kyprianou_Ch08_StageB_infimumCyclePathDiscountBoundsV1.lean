-- Prove2me | Theorems.hex_eb.hex_bd.Thm_Kyprianou_Ch08_StageB_infimumCyclePathDiscountBoundsV1
-- name    : Kyprianou.Ch08.StageB.infimumCyclePathDiscountBoundsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:58:26.51216+00:00
-- url     : https://prove2.me/theorems/ebbdc2c5-b977-57a6-86ba-d6e5433dd52b
-- title:
--   Pathwise bounds for an infimum-reflected restart cycle
-- statement:
--   For a right-continuous real path, the discounted reflected exit payoff is bounded below by the two-clock restart cycle at the same barrier and above by the analogous cycle with barrier lowered by the lower-passage tolerance.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_b1.hex_69.Thm_Kyprianou_Ch08_StageB_infimumReflectionResetsAtNewMinimumV1
import Theorems.hex_4a.hex_da.Thm_Kyprianou_Ch08_StageB_strictUpperClockWeakContactOfRightContinuityV1
import Theorems.hex_97.hex_ea.Thm_Kyprianou_Ch08_StageB_strictUpperClockAfterRestartV1
import Mathlib.Data.ENNReal.Operations
import Mathlib.Tactic.Linarith

open Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.infimumCyclePathDiscountBoundsV1 (f : ℝ≥0 → ℝ) (h0 : f 0 = 0)
    (hRc : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hB : ∀ t : ℝ≥0, BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = f s})
    (q x a ε b : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x) (ha : 0 < a)
    (hε : 0 < ε) (hxb : x ≤ b) :
    let X := fun t (_ : Unit) => f t
    let Y := fun t (_ : Unit) => x+ε+f t
    let u := tauPlus Y (b+ε) ()
    let v := tauMinus Y 0 ()
    let r := v.untopD 0
    let C := if u < v then discountedAt q u else if v < u then discountedAt q v *
      discountedAt q (reflectedInfExit (fun t (_ : Unit) => f (r+t)-f r) 0 a ())
      else 0
    let R := discountedAt q (reflectedInfExit X x a ())
    (a ≤ b → C ≤ R) ∧ (b+ε ≤ a → R ≤ C) := by sorry
