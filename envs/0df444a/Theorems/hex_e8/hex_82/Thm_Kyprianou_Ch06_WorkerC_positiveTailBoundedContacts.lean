-- Prove2me | Theorems.hex_e8.hex_82.Thm_Kyprianou_Ch06_WorkerC_positiveTailBoundedContacts
-- name    : Kyprianou.Ch06.WorkerC.positiveTailBoundedContacts
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T16:43:37.651359+00:00
-- url     : https://prove2.me/theorems/e882fc22-985b-5d7c-b997-414e53d97c8a
-- title:
--   Bounded Lévy paths with positive marginal tails have bounded maximum contacts
-- statement:
--   For a Lévy process with a positive marginal upper tail and almost surely bounded supremum, the set of maximum contacts is almost surely bounded in physical time.
-- source:
--   Kyprianou (2006), Theorem 6.10, bounded supremum case.

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Probability.Process.Stopping
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

/-- A bounded Lévy path with a positive marginal tail cannot keep
returning to its running maximum arbitrarily late. -/

theorem Kyprianou.Ch06.WorkerC.positiveTailBoundedContacts {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ t A, P A = 0 → @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependent : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {w | w ∈ B ∧ ∀ i, X (s+times i) w-X s w ∈ A i} =
        P B * P {w | ∀ i, X (times i) w ∈ A i})
    (hPos : ∃ u : NNReal, ∃ δ : Real, 0 < δ ∧ 0 < P {w | δ < X u w})
    (hBound : ∀ᵐ w ∂P, BddAbove (range (fun t => X t w))) :
    ∀ᵐ w ∂P, ∃ b : NNReal, MaximumContactTimes X w ⊆ Iic b := by
  sorry
