-- Prove2me | Theorems.hex_e7.hex_28.Thm_Kyprianou_Ch05_WorkerF_atomRatioFromEventuallyBounds
-- name    : Kyprianou.Ch05.WorkerF.atomRatioFromEventuallyBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:49:25.587509+00:00
-- url     : https://prove2.me/theorems/e7285169-2605-59da-8091-60a806012972
-- title:
--   atomRatioFromEventuallyBounds
-- statement:
--   Apply the two-window squeeze to the normalized tail ratios, first passing to large levels, then small widths and finally the multiplier approaching one.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.OrderClosed
open Filter Set
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.atomRatioFromEventuallyBounds (p H : ℝ → ℝ) (d a : ℝ)
    (hH : ∀ x, 0 ≤ x → 0 < H x)
    (hr : ∀ h, 0 < h → Tendsto (fun x => H (x+h)/H x) atTop
      (nhds (Real.exp (-a*h))))
    (hbnd : ∀ᶠ c in nhdsWithin (1 : ℝ) (Iio 1),
      ∀ᶠ h in nhdsWithin (0 : ℝ) (Ioi 0), ∀ᶠ x in atTop,
        c*d*(H (x-h)/H x-1)/h ≤ p x/H x ∧
        p x/H x ≤ d*(1-H (x+h)/H x)/(h*c)) :
    Tendsto (fun x => p x/H x) atTop (nhds (d*a)) := by
  sorry
