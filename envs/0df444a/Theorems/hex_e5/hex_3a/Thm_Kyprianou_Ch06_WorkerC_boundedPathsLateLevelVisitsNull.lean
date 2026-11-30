-- Prove2me | Theorems.hex_e5.hex_3a.Thm_Kyprianou_Ch06_WorkerC_boundedPathsLateLevelVisitsNull
-- name    : Kyprianou.Ch06.WorkerC.boundedPathsLateLevelVisitsNull
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:34:38.958071+00:00
-- url     : https://prove2.me/theorems/e53ab9ca-8c5a-5fda-8784-c08b8b7bed1f
-- title:
--   Bounded paths cannot visit an accessible level at arbitrarily late stopping times
-- statement:
--   For arbitrarily delayed finite visits above a level l and positive probability of an increment exceeding K-l, the event that the path stays below K while all those visits are finite has probability zero.
-- source:
--   Kyprianou (2006), Theorem 6.10, bounded-supremum case.

import Theorems.hex_42.hex_47.Thm_Kyprianou_Ch06_WorkerC_generalStoppedLevyPathLaw
import Theorems.hex_74.hex_ed.Thm_Kyprianou_Ch01_aemeasurableRightContinuousRealRandomTimeEvaluation
import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Probability.Process.Stopping
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.boundedPathsLateLevelVisitsNull {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hAdapted : ∀ t, Measurable[F t] (X t))
    (hIndependent : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal)
      (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] B →
      P {w | w ∈ B ∧ (∀ i, X (s+times i) w-X s w ∈ A i)} =
        P B * P {w | ∀ i, X (times i) w ∈ A i})
    (K l : Real) (u : NNReal) (hp : 0 < P {w | K-l < X u w})
    (T : Nat → Omega → WithTop NNReal)
    (hstop : ∀ n, IsStoppingTime F (T n))
    (hdelay : ∀ (n : Nat) (w : Omega), ((n : NNReal) : WithTop NNReal) ≤ T n w)
    (hvalue : ∀ᵐ w ∂P, ∀ n, T n w ≠ ⊤ → l ≤ X ((T n w).untopD 0) w) :
    P {w | (∀ t, X t w ≤ K) ∧ ∀ n, T n w ≠ ⊤} = 0 := by
  sorry
