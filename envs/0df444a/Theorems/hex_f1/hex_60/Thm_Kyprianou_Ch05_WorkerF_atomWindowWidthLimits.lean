-- Prove2me | Theorems.hex_f1.hex_60.Thm_Kyprianou_Ch05_WorkerF_atomWindowWidthLimits
-- name    : Kyprianou.Ch05.WorkerF.atomWindowWidthLimits
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:36:36.333223+00:00
-- url     : https://prove2.me/theorems/f1605283-d923-4959-8ff9-155f8bbb9d2c
-- title:
--   atomWindowWidthLimits
-- statement:
--   Both window slopes converge to the correct limiting bounds as width decreases.
-- source:
--   Kyprianou (2006), Exercise 5.8, creeping atom squeeze

import Mathlib
open MeasureTheory Filter Set
open scoped Topology ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.atomWindowWidthLimits
    (d a c : ℝ)
    (hp : Tendsto (fun h : ℝ => (Real.exp (a*h)-1)/h)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds a))
    (hn : Tendsto (fun h : ℝ => (Real.exp ((-a)*h)-1)/h)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (-a))) :
    Tendsto (fun h : ℝ => c*d*(Real.exp (a*h)-1)/h)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (c*d*a)) ∧
    Tendsto (fun h : ℝ => d*(1-Real.exp (-a*h))/(h*c))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (d*a/c))  := by
  sorry
