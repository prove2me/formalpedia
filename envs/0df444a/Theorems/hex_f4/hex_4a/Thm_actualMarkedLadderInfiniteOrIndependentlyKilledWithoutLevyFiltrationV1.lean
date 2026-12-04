-- Prove2me | Theorems.hex_f4.hex_4a.Thm_actualMarkedLadderInfiniteOrIndependentlyKilledWithoutLevyFiltrationV1
-- name    : actualMarkedLadderInfiniteOrIndependentlyKilledWithoutLevyFiltrationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T20:44:53.420306+00:00
-- url     : https://prove2.me/theorems/f44af2a0-52d4-548b-8d6d-c61d480e1bbe
-- title:
--   Actual marked ladder paths are genuine bivariate subordinators up to independent killing
-- statement:
--   Marked admissible maximum clocks yield either a genuine unkilled bivariate ladder process, or a càdlàg monotone bivariate subordinator stopped by an independent positive exponential lifetime, with the same joint lifetime and entire raw stopped path law. No compatibility with the original chronological filtration is assumed.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib
import Mathlib.Topology.Order.LeftRightLim
import Theorems.hex_4c.hex_df.Thm_AvramDividend_Classical_dense_timeSup_with_endpoint
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_f0.hex_c2.Thm_AvramDividend_Classical_runningSup_right_continuous_of_right_continuous
import Theorems.hex_74.hex_ed.Thm_Kyprianou_Ch01_aemeasurableRightContinuousRealRandomTimeEvaluation
import Theorems.hex_36.hex_3e.Thm_Kyprianou_Ch06_WorkerC_boundedLadderPathCadlag
import Theorems.hex_e8.hex_82.Thm_Kyprianou_Ch06_WorkerC_completeRegenerativeFiltration
import Theorems.hex_0b.hex_76.Thm_Kyprianou_Ch06_WorkerC_finiteLadderMeasurableMonotone
import Theorems.hex_a8.hex_ba.Thm_Kyprianou_Ch06_WorkerC_finiteLifetimeMultiplicativeSurvivalExp
import Theorems.hex_1d.hex_d9.Thm_Kyprianou_Ch06_WorkerC_genuineKilledLawFromRegeneration
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_01.hex_28.Thm_Kyprianou_Ch06_WorkerC_ladderObservablesMeasurable
import Theorems.hex_27.hex_b3.Thm_Kyprianou_Ch06_WorkerC_ladderStartsAtZeroIncludingKilling
import Theorems.hex_fc.hex_02.Thm_Kyprianou_Ch06_WorkerC_markedKilledLadderRegeneration
import Theorems.hex_c6.hex_81.Thm_Kyprianou_Ch06_inverseLocalTimeStoppingTimesComplete
import Theorems.hex_53.hex_ee.Thm_Kyprianou_Ch06_markedKilledLadderRegenerationNatural
open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem actualMarkedLadderInfiniteOrIndependentlyKilledWithoutLevyFiltrationV1
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
:
    let Path := {p : NNReal → NNReal × NNReal //
      p 0 = (0, 0) ∧
      Monotone (fun t : NNReal => (p t).1) ∧
      Monotone (fun t : NNReal => (p t).2) ∧
      ∀ t : NNReal, ContinuousWithinAt p (Set.Ici t) t ∧
        (t = 0 ∨ ∃ x : NNReal × NNReal,
          Tendsto p (nhdsWithin t (Set.Iio t)) (nhds x))}
    let bounded : Set Omega :=
      {omega | BddAbove (Set.range (fun t : NNReal => X t omega))}
    let totalLocalTime : Omega → WithTop NNReal := fun omega =>
      sSup ((fun t : NNReal => (L t omega : WithTop NNReal)) '' Set.univ)
    let ladder : NNReal → Omega → NNReal × NNReal := fun t omega =>
      ((inverseLocalTime L t omega).untopD 0,
        (runningMaximum X
          ((inverseLocalTime L t omega).untopD 0) omega).toNNReal)
    let killed : Omega → NNReal → WithTop NNReal × WithTop NNReal :=
      fun omega t => if (t : WithTop NNReal) < totalLocalTime omega then
        (((ladder t omega).1 : WithTop NNReal), ((ladder t omega).2 : WithTop NNReal))
      else (⊤, ⊤)
    IsIndependentlyMarkedMaximumClock P X L →
    ((∀ᵐ w ∂P, totalLocalTime w = ⊤) ∧ IsBivariateSubordinator P ladder) ∨
      (∃ q : Real, 0 < q ∧
        (∀ t : NNReal,
          P {omega | (t : WithTop NNReal) < totalLocalTime omega} =
            ENNReal.ofReal (Real.exp (-q * (t : Real)))) ∧
        ∃ Q : Measure (Path × NNReal),
          IsProbabilityMeasure Q ∧
          IsBivariateSubordinator Q (fun t z => z.1.1 t) ∧
          (∀ t : NNReal,
            Q {z | t < z.2} =
              ENNReal.ofReal (Real.exp (-q * (t : Real)))) ∧
          (∀ (k : Nat) (times : Fin k → NNReal)
            (A : Fin k → Set (NNReal × NNReal)) (B : Set NNReal),
            (∀ i, MeasurableSet (A i)) → MeasurableSet B →
            Q {z | z.2 ∈ B ∧
              (∀ i : Fin k, z.1.1 (times i) ∈ A i)} =
              Q {z | z.2 ∈ B} *
              Q {z | ∀ i : Fin k, z.1.1 (times i) ∈ A i}) ∧
          (∀ (k : Nat) (times : Fin k → NNReal)
            (A : Fin k → Set (WithTop NNReal × WithTop NNReal)),
            (∀ i, MeasurableSet (A i)) →
            P {omega | ∀ i : Fin k, killed omega (times i) ∈ A i} =
            Q {z | ∀ i : Fin k,
              (if times i < z.2 then
                (((z.1.1 (times i)).1 : WithTop NNReal),
                 ((z.1.1 (times i)).2 : WithTop NNReal))
               else (⊤, ⊤)) ∈ A i}) ∧
          Measure.map (fun omega => (totalLocalTime omega, killed omega)) P =
            Measure.map (fun z : Path × NNReal =>
              ((z.2 : WithTop NNReal), fun t : NNReal =>
                if t < z.2 then
                  (((z.1.1 t).1 : WithTop NNReal), ((z.1.1 t).2 : WithTop NNReal))
                else (⊤, ⊤))) Q) := by
  sorry
