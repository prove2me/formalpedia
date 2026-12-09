-- Prove2me | Theorems.hex_e3.hex_43.Thm_Noba2021_Bridges_reflectedExitPairCoalescence
-- name    : Noba2021.Bridges.reflectedExitPairCoalescence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:57:14.577468+00:00
-- url     : https://prove2.me/theorems/e343f9de-79c8-5dab-bb50-0af3d3b5e7f3
-- title:
--   Two upper-reflected paths coalesce at the first upper record
-- statement:
--   When the original path exits upward first, any larger starting reserve produces the same lower-exit time after the common upper record.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_f8.hex_df.Thm_Noba2021_Bridges_bandExitClassification
import Theorems.hex_0e.hex_5a.Thm_Noba2021_Bridges_upperReflectedExitAtFirstContact
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Theorems.hex_f1.hex_e4.Thm_Noba2021_Bridges_strictPassageOrder
import Mathlib
open MeasureTheory ProbabilityTheory Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.reflectedExitPairCoalescence (X : ℝ≥0 → ℝ) (hX : IsCadlag X) (h0 : X 0 = 0)
    (a x y : ℝ) (ha : 0 < a) (hx : x ∈ Icc 0 a) (hxy : x ≤ y) :
    let U := firstAbove (fun t (_ : Unit) => x+X t) a ()
    let D (z : ℝ) := firstBelow (fun t (_ : Unit) => z+X t) 0 ()
    let C (z : ℝ) := firstAbove (fun t (_ : Unit) =>
      max (a-z) (LevyExtrema.SBA.runSup X t)-X t) a ()
    C x ≤ C y ∧ C y ≤ D y ∧ (D x < U → C x = D x) ∧ (¬ D x < U → C x = C y) := by sorry
