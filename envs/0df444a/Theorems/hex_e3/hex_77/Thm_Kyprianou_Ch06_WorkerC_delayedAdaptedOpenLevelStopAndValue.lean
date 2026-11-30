-- Prove2me | Theorems.hex_e3.hex_77.Thm_Kyprianou_Ch06_WorkerC_delayedAdaptedOpenLevelStopAndValue
-- name    : Kyprianou.Ch06.WorkerC.delayedAdaptedOpenLevelStopAndValue
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T16:56:40.502907+00:00
-- url     : https://prove2.me/theorems/e377a67f-40a8-5f5b-a966-47ae3b0fe1b1
-- title:
--   Delayed open-level entrances of adapted right-continuous processes are stopping times
-- statement:
--   For an adapted right-continuous real process on a complete right-continuous filtration, delayed first open-level entrances are stopping times, and their finite evaluations satisfy the closed-level inequality.
-- source:
--   Kyprianou (2006), Definition 6.1; generic extension of the delayed Lévy entrance proof to reflected drawdown.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.delayedAdaptedOpenLevelStopAndValue
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hRight : ∀ᵐ w ∂P, ∀ t : NNReal, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (a : NNReal) (K : Real) :
    let T : Omega → WithTop NNReal := fun w =>
      sInf ((fun v : NNReal => (v : WithTop NNReal)) '' {v | a ≤ v ∧ K < X v w})
    IsStopTime F T ∧
      (∀ᵐ w ∂P, T w ≠ ⊤ → a ≤ (T w).untopD 0 ∧ K ≤ X ((T w).untopD 0) w) := by
  sorry
