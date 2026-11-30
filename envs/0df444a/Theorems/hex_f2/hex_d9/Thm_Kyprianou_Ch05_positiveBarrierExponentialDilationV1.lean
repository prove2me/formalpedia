-- Prove2me | Theorems.hex_f2.hex_d9.Thm_Kyprianou_Ch05_positiveBarrierExponentialDilationV1
-- name    : Kyprianou.Ch05.positiveBarrierExponentialDilationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:51:44.688238+00:00
-- url     : https://prove2.me/theorems/f2d9898e-9080-5300-825e-7b2d5583c1cd
-- title:
--   Positive spatial dilation of an exponentially weighted barrier integral
-- statement:
--   Positive spatial dilation of an exponentially weighted barrier integral
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.positiveBarrierExponentialDilationV1 (m : Real → Real) (q t : Real) (ht : 0 < t) :
    (∫ x in Ioi (0 : Real), Real.exp (-q*x)*m (t*x)) =
      t⁻¹ * ∫ x in Ioi (0 : Real), Real.exp (-(q/t)*x)*m x := by sorry
