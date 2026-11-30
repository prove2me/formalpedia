-- Prove2me | Theorems.hex_e7.hex_44.Thm_Kyprianou_Ch05_quadrupleCrossingMeasurableV1
-- name    : Kyprianou.Ch05.quadrupleCrossingMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:00:57.24266+00:00
-- url     : https://prove2.me/theorems/e7447ae9-c363-498e-aaa4-d602d5583980
-- title:
--   Measurability of the bivariate strict passage crossing region
-- statement:
--   Measurability of the bivariate strict passage crossing region. Each coordinate map is continuous; intersect the preimages of the four Borel sets and the two measurable order conditions.
-- source:
--   Kyprianou (2006), Chapter 5, Exercises 5.2 and 5.4, supporting lemmas.

import Mathlib
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.quadrupleCrossingMeasurableV1
    (x : Real) (T S B A : Set Real)
    (hT : MeasurableSet T) (hS : MeasurableSet S)
    (hB : MeasurableSet B) (hA : MeasurableSet A) :
    MeasurableSet {q : (Real × Real) × (Real × Real) |
      q.2.1 ∈ T ∧ q.1.1 ∈ S ∧ x - q.1.2 ∈ B ∧
      q.1.2 + q.2.2 - x ∈ A ∧
      q.1.2 ≤ x ∧ x < q.1.2 + q.2.2} := by sorry
