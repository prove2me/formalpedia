-- Prove2me | Theorems.hex_ee.hex_d9.Thm_Kyprianou_Ch06_WorkerC_divergentContactStopsForceClockUnbounded
-- name    : Kyprianou.Ch06.WorkerC.divergentContactStopsForceClockUnbounded
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:01:09.249327+00:00
-- url     : https://prove2.me/theorems/eed9bcd7-84fd-556b-993b-172a03b11898
-- title:
--   Divergent maximum contact stopping times force infinite local-time lifetime
-- statement:
--   If a sequence of finite maximum-contact stopping times diverges almost surely, an admissible local-time clock is unbounded almost surely, equivalently all inverse levels are finite.
-- source:
--   Kyprianou (2006), Theorem 6.10; extension of the verified unbounded-supremum proof to arbitrary divergent contact stops.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.divergentContactStopsForceClockUnbounded
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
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
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (T : Nat → Omega → WithTop NNReal)
    (hstop : ∀ n, IsStopTime F (T n))
    (hcontacts : ∀ᵐ w ∂P, ∀ n, T n w ≠ ⊤ ∧
      X ((T n w).untopD 0) w = runningMaximum X ((T n w).untopD 0) w)
    (hdiv : ∀ᵐ w ∂P, ∀ r : NNReal, ∃ n : Nat, ∀ m : Nat, n ≤ m →
      r ≤ (T m w).untopD 0) :
    ∀ᵐ w ∂P, ∀ s : NNReal, inverseLocalTime L s w ≠ ⊤ := by
  sorry
