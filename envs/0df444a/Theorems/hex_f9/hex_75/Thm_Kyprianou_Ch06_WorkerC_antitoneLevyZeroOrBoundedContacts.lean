-- Prove2me | Theorems.hex_f9.hex_75.Thm_Kyprianou_Ch06_WorkerC_antitoneLevyZeroOrBoundedContacts
-- name    : Kyprianou.Ch06.WorkerC.antitoneLevyZeroOrBoundedContacts
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T16:47:26.679146+00:00
-- url     : https://prove2.me/theorems/f9755215-43e7-5446-9753-ef8d1c333f16
-- title:
--   Nonincreasing Lévy process is zero or has bounded maximum contact times
-- statement:
--   For an almost surely nonincreasing Lévy process, either every path is almost surely zero or the maximum contact times are almost surely bounded. In the latter case a deterministic increment has positive probability of being negative, so a geometric bound forces eventual strict negativity.
-- source:
--   Kyprianou (2006), Theorem 6.10, bounded supremum case.

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- A nonincreasing Lévy process either vanishes or eventually leaves
its initial running maximum forever. -/

theorem Kyprianou.Ch06.WorkerC.antitoneLevyZeroOrBoundedContacts {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hAdapted : ∀ t, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependent : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {w | w ∈ B ∧ ∀ i, X (s+times i) w-X s w ∈ A i} =
        P B * P {w | ∀ i, X (times i) w ∈ A i})
    (hAnti : ∀ᵐ w ∂P, Antitone (fun t => X t w)) :
    (∀ᵐ w ∂P, ∀ t, X t w = 0) ∨
      (∀ᵐ w ∂P, ∃ b : NNReal, MaximumContactTimes X w ⊆ Iic b) := by
  sorry
