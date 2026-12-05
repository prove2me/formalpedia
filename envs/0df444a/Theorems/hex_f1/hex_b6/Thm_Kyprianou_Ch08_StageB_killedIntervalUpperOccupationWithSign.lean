-- Prove2me | Theorems.hex_f1.hex_b6.Thm_Kyprianou_Ch08_StageB_killedIntervalUpperOccupationWithSign
-- name    : Kyprianou.Ch08.StageB.killedIntervalUpperOccupationWithSign
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:58:17.368913+00:00
-- url     : https://prove2.me/theorems/f1b649e4-95aa-52f8-b5db-da78913b7b7b
-- title:
--   Nonnegative scale primitive for a killed upper occupation band
-- statement:
--   The real scale-primitive formula for upper occupation of an ordinary killed interval is nonnegative, with the corresponding exact ENNReal measure value.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.killedIntervalUpperOccupationWithSign (W : ℝ → ℝ) (hW : Monotone W) (h0 : ∀ z < 0, W z = 0)
    (a x y d : ℝ) (hx : 0 ≤ x) (_hxa : x ≤ a) (hy : 0 ≤ y) (hya : y ≤ a) (hd : 0 ≤ d)
    (hD : ∀ t ∈ Icc (0 : ℝ) (a+d), 0 ≤
      W (a-x) * W (a+d-t) / W (a+d) - W (a-x-t)) :
    let J := fun z : ℝ => ∫ t in (0 : ℝ)..z, W t
    let V := (volume.restrict (Icc (0 : ℝ) (a+d))).withDensity
      (fun t => ENNReal.ofReal (W (a-x) * W (a+d-t) / W (a+d) - W (a-x-t)))
    let G := W (a-x) * J (y+d) / W (a+d) - J (max (y-x) 0)
    0 ≤ G ∧ V (Ici (a-y)) = ENNReal.ofReal G := by sorry
