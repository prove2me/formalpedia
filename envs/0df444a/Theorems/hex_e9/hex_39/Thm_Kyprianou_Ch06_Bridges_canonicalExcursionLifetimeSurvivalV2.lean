-- Prove2me | Theorems.hex_e9.hex_39.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionLifetimeSurvivalV2
-- name    : Kyprianou.Ch06.Bridges.canonicalExcursionLifetimeSurvivalV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:13:56.654392+00:00
-- url     : https://prove2.me/theorems/e939a845-608c-55df-b54f-fb5140b6efd6
-- title:
--   Canonical excursion clock survival and killing rate dichotomy
-- statement:
--   The total local time of an admissible Lévy maximum clock has exponential survival with a nonnegative rate. An almost surely unbounded supremum forces rate zero; an almost surely bounded supremum of a nonzero process forces a strictly positive rate.
-- source:
--   Kyprianou (2006), Theorems 6.10 and 6.15

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.canonicalExcursionLifetimeSurvivalV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    ∃ q : Real, 0 ≤ q ∧
      (∀ t : NNReal, P {w | (t : WithTop NNReal) < totalLocalTimeV2 L w} =
        ENNReal.ofReal (Real.exp (-q * (t : Real)))) ∧
      (P {w | ¬ BddAbove (Set.range (fun t : NNReal => X t w))} = 1 → q = 0) ∧
      (P {w | BddAbove (Set.range (fun t : NNReal => X t w))} = 1 →
        P {w | ∀ t : NNReal, X t w = 0} ≠ 1 → 0 < q) := by
  sorry
