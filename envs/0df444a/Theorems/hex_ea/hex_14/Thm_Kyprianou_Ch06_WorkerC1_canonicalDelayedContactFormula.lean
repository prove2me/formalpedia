-- Prove2me | Theorems.hex_ea.hex_14.Thm_Kyprianou_Ch06_WorkerC1_canonicalDelayedContactFormula
-- name    : Kyprianou.Ch06.WorkerC1.canonicalDelayedContactFormula
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:40:43.089136+00:00
-- url     : https://prove2.me/theorems/ea14afb8-eab3-5423-9725-76049f80ab92
-- title:
--   Universal countable-coordinate formula for delayed maximum contact times
-- statement:
--   For a real Levy process on its completed natural filtration, a fixed countable dense set of times containing zero provides a measurable raw-path formula for the first maximum contact at or after any deterministic delay. This formula uses rational near-contact times and an increasing limit as the tolerance tends to zero, and agrees almost surely with the actual delayed contact, including its attainment when finite.
-- source:
--   Kyprianou (2006), Theorem 6.7; Kingman/Bertoin regenerative-set normalised delayed contact construction.

import Theorems.hex_8c.hex_4d.Thm_Kyprianou_Ch06_WorkerC_runningMaximumAdaptedRightContinuous
import Theorems.hex_4c.hex_df.Thm_AvramDividend_Classical_dense_timeSup_with_endpoint
import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Theorems.hex_e3.hex_77.Thm_Kyprianou_Ch06_WorkerC_delayedAdaptedOpenLevelStopAndValue
import Theorems.hex_97.hex_12.Thm_Kyprianou_Ch06_WorkerC_delayedContactFromApproximateClocks
import Theorems.hex_d4.hex_fa.Thm_Kyprianou_Ch03_monotoneStoppingSupValuesLimitV1
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC1.canonicalDelayedContactFormula {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hNatural : Kyprianou.Ch03.IsCompletedNaturalFiltration P (fun t w => if t = 0 then 0 else X t w) F)
    (hF : IsFiltration (fun t => F t) ∧ IsRightContinuousFiltration (fun t => F t))
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t, @Measurable Omega Real (F t) inferInstance (X t))
    (a : NNReal) (D0 : Set NNReal) (hD0c : D0.Countable) (hD0d : Dense D0)
    (hD00 : (0 : NNReal) ∈ D0) :
    let C : Omega → WithTop NNReal := fun w => sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t | a ≤ t ∧ X t w = runningMaximum X t w})
    let g (t : NNReal) (z : NNReal → Real) : Real :=
      max (⨆ u : {u : NNReal // u ∈ D0 ∧ u ≤ t}, z u.1) (z t)
    let W (n : Nat) (z : NNReal → Real) : WithTop NNReal := ⨅ q : ℚ≥0,
      if a ≤ (q : NNReal) ∧ -(1 / ((n : Real)+1)) < z (q : NNReal) - g (q : NNReal) z
      then ((q : NNReal) : WithTop NNReal) else ⊤
    let G : (NNReal → Real) → WithTop NNReal := fun z => ⨆ n, W n z
    Measurable G ∧
      (∀ᵐ w ∂P, G (fun t => X t w) = C w ∧
        (C w ≠ ⊤ → a ≤ (C w).untopD 0 ∧
          X ((C w).untopD 0) w = runningMaximum X ((C w).untopD 0) w)) := by
  sorry
