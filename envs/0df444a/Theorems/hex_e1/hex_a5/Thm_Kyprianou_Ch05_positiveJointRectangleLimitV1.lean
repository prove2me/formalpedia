-- Prove2me | Theorems.hex_e1.hex_a5.Thm_Kyprianou_Ch05_positiveJointRectangleLimitV1
-- name    : Kyprianou.Ch05.positiveJointRectangleLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:28:27.351796+00:00
-- url     : https://prove2.me/theorems/e1a533d5-e23a-5b44-be87-8a41de391c56
-- title:
--   Positive rectangle convergence from joint upper tails
-- statement:
--   Convergence of joint upper tails of eventually finite measures implies convergence of positive half-open rectangle masses.
-- source:
--   Kyprianou (2006), Theorem 5.7

import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.positiveJointRectangleLimitV1
    {I : Type} (l : Filter I) (M : I → Measure (Real × Real))
    (R : Measure (Real × Real)) [IsFiniteMeasure R]
    (hFin : ∀ᶠ i in l, IsFiniteMeasure (M i))
    (hTail : ∀ a b : Real, 0 < a → 0 ≤ b →
      Tendsto (fun i => (M i (Ioi a ×ˢ Ioi b)).toReal) l
        (nhds (R (Ioi a ×ˢ Ioi b)).toReal))
    (a A b B : Real) (ha : 0 < a) (haA : a < A) (hb : 0 ≤ b) (hbB : b < B) :
    Tendsto (fun i => (M i (Ioc a A ×ˢ Ioc b B)).toReal) l
      (nhds (R (Ioc a A ×ˢ Ioc b B)).toReal) := by sorry
