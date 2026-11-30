-- Prove2me | Theorems.hex_de.hex_e7.Thm_Kyprianou_Ch06_Bridges_jointWeightedFourierCancellationV2
-- name    : Kyprianou.Ch06.Bridges.jointWeightedFourierCancellationV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:19:47.030129+00:00
-- url     : https://prove2.me/theorems/dee78d09-90a8-5efc-b2d3-0393a2763681
-- title:
--   Finite weighted Fourier identification and recovery of the underlying Lévy measures
-- statement:
--   Finite weighted joint Fourier transforms identify the weighted measures; inverse density recovers the underlying measures wherever the weight is positive and finite almost everywhere. Apply to the positive-time restrictions with weight t, or the symmetric Fourier weight after restriction.
-- source:
--   Kyprianou (2006), Corollary 6.19

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
open MeasureTheory Set Filter
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.jointWeightedFourierCancellationV2 (mu nu : Measure (NNReal × Real))
    (w : NNReal × Real → ENNReal) (hw : Measurable w)
    (hm0 : ∀ᵐ z ∂mu, w z ≠ 0) (hmT : ∀ᵐ z ∂mu, w z ≠ ⊤)
    (hn0 : ∀ᵐ z ∂nu, w z ≠ 0) (hnT : ∀ᵐ z ∂nu, w z ≠ ⊤)
    [IsFiniteMeasure (mu.withDensity w)] [IsFiniteMeasure (nu.withDensity w)]
    (h : ∀ v t : Real,
      (∫ z, Complex.exp (Complex.I * (↑(v*(z.1 : Real)+t*z.2) : Complex))
        ∂mu.withDensity w) =
      (∫ z, Complex.exp (Complex.I * (↑(v*(z.1 : Real)+t*z.2) : Complex))
        ∂nu.withDensity w)) : mu = nu := by
  sorry
