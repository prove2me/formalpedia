-- Prove2me | Theorems.hex_f8.hex_5d.Thm_Kyprianou_Ch06_WorkerC_maximumOccupationPositiveCriterion
-- name    : Kyprianou.Ch06.WorkerC.maximumOccupationPositiveCriterion
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:23:40.319134+00:00
-- url     : https://prove2.me/theorems/f85d0310-f109-547b-a144-148c48735640
-- title:
--   Positivity of a maximum occupation coefficient
-- statement:
--   Under the hypotheses of Theorem 6.8, any nonnegative coefficient realising the occupation identity is positive exactly when paths have bounded variation on compact intervals and zero is irregular for the open negative half-line.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.8

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.maximumOccupationPositiveCriterion
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hClosedRegular : IsRegularFor P X 0 (Set.Ici 0))
    (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (a : NNReal)
    (hOccupation : (∀ᵐ omega ∂P, ∀ t : NNReal,
      (∫ s in Set.Icc (0 : NNReal) t,
        if X s omega = runningMaximum X s omega
        then (1 : Real) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) =
          (a : Real) * (L t omega : Real))) :
    (0 < a ↔
      ((∀ᵐ omega ∂P, ∀ T : NNReal,
          ∃ C : Real, 0 ≤ C ∧
            ∀ (n : Nat) (times : Fin (n + 1) → NNReal),
              StrictMono times → times (Fin.last n) ≤ T →
              (∑ i : Fin n,
                |X (times i.succ) omega -
                  X (times i.castSucc) omega|) ≤ C) ∧
        IsIrregularFor P X 0 (Set.Iio 0))) := by
  sorry
