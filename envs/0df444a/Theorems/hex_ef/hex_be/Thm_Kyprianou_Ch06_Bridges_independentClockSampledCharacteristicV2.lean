-- Prove2me | Theorems.hex_ef.hex_be.Thm_Kyprianou_Ch06_Bridges_independentClockSampledCharacteristicV2
-- name    : Kyprianou.Ch06.Bridges.independentClockSampledCharacteristicV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:23:00.090214+00:00
-- url     : https://prove2.me/theorems/efbe315e-baed-5502-8e5e-8e878333fe12
-- title:
--   Characteristic integration at countably sampled independent clocks
-- statement:
--   Use the independent clock and full path product law; countably indexed evaluations are jointly measurable and the characteristic integrand has unit norm. Integrate in the path variable first and substitute the deterministic-time characteristic identity.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegrableOn
open scoped NNReal ENNReal
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set

/-- Conditional characteristic integration for a countably valued time
chosen from an independent clock. -/
theorem Kyprianou.Ch06.Bridges.independentClockSampledCharacteristicV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (e : Omega → NNReal)
    (hX : ∀ t, Measurable (X t)) (he : Measurable e)
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i})
    (k : NNReal → Nat) (hk : Measurable k) (s : Nat → NNReal)
    (v theta : Real) (psi : Complex)
    (hPsi : ∀ t : NNReal, (∫ w, Complex.exp
      (Complex.I * (↑(theta * X t w) : Complex)) ∂P) =
      Complex.exp (-(↑(t : Real) : Complex) * psi)) :
    (∫ w, Complex.exp (Complex.I * (↑(v * (e w : Real)) : Complex)) *
      Complex.exp (Complex.I * (↑(theta * X (s (k (e w))) w) : Complex)) ∂P) =
    ∫ w, Complex.exp (Complex.I * (↑(v * (e w : Real)) : Complex)) *
      Complex.exp (-(↑(s (k (e w)) : Real) : Complex) * psi) ∂P := by
  sorry
