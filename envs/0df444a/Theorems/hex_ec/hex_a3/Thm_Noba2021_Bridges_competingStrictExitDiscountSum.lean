-- Prove2me | Theorems.hex_ec.hex_a3.Thm_Noba2021_Bridges_competingStrictExitDiscountSum
-- name    : Noba2021.Bridges.competingStrictExitDiscountSum
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:34:19.881463+00:00
-- url     : https://prove2.me/theorems/eca339ba-3f8e-5e2a-818f-14907a81e415
-- title:
--   Two-sided competing exit payoffs sum to discount at exit
-- statement:
--   The upper and lower first passage times cannot tie at any finite time by right-continuous contact on opposite sides.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_98.hex_a8.Thm_Noba2021_Bridges_finiteStrictPassageContact
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.competingStrictExitDiscountSum (Y : ℝ≥0 → ℝ) (q a : ℝ) (ha : 0<a)
    (hR : ∀ t, ContinuousWithinAt Y (Ici t) t) :
    let u := firstAbove (fun t (_ : Unit) => Y t) a ()
    let d := firstBelow (fun t (_ : Unit) => Y t) 0 ()
    (if u<d then disc q u else 0)+(if d<u then disc q d else 0)=disc q (min u d) := by sorry
