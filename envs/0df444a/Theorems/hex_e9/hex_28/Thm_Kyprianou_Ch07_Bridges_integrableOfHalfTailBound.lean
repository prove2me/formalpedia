-- Prove2me | Theorems.hex_e9.hex_28.Thm_Kyprianou_Ch07_Bridges_integrableOfHalfTailBound
-- name    : Kyprianou.Ch07.Bridges.integrableOfHalfTailBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:44:15.879874+00:00
-- url     : https://prove2.me/theorems/e9284dc2-ab87-58ca-b75d-7e83e0dbcf03
-- title:
--   Integrability from a half-probability tail comparison
-- statement:
--   Apply the layer-cake formula to both almost surely nonnegative variables. Multiply the pointwise tail comparison by two and integrate; the finite integral of the comparison variable implies the finite integral of the target variable.
-- source:
--   Kyprianou (2006), Exercise 7.2; maximal inequality and integrated tails.

import Mathlib.MeasureTheory.Integral.Layercake
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.integrableOfHalfTailBound {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (Y Z : Omega → Real) (hY : AEMeasurable Y P)
    (hy : 0 ≤ᵐ[P] Y) (hz : 0 ≤ᵐ[P] Z) (hZ : Integrable Z P)
    (h : ∀ t : Real, 0 < t →
      P {w | t < Y w} * (1/2 : ENNReal) ≤ P {w | t < Z w}) :
    Integrable Y P := by
  sorry
