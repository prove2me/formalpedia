-- Prove2me | Theorems.hex_e9.hex_4e.Thm_Kyprianou_Ch06_stableRunningMaximumContinuousClock
-- name    : Kyprianou.Ch06.stableRunningMaximumContinuousClock
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:35:18.547477+00:00
-- url     : https://prove2.me/theorems/e94e797c-a75f-5df0-bd00-88ba3badf598
-- title:
--   The running maximum of a spectrally negative stable law is a continuous local time
-- statement:
--   For a strictly stable spectrally negative Lévy process with the supplied admissible maximum clock and complete adapted filtration, its running maximum itself is a continuous local time at the maximum.
-- source:
--   Kyprianou (2006), Exercise 6.6; Theorem 6.7.

import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06

theorem stableRunningMaximumContinuousClock
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (alpha : Real)
    (hAlpha : 1 < alpha ∧ alpha < 2)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ (t : NNReal) (lambda : Real), 0 ≤ lambda →
      (∫ omega,
        Real.exp (lambda * X t omega) ∂P) =
        Real.exp ((t : Real) * (lambda ^ alpha)))
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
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
    IsContinuousLocalTimeAtMaximum P F X
      (fun t w => (runningMaximum X t w).toNNReal) := by
  sorry

end Kyprianou.Ch06
