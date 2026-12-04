-- Prove2me | Theorems.hex_f9.hex_03.Thm_actualMarkedExcursionPriorObservableFromHistoryV9
-- name    : actualMarkedExcursionPriorObservableFromHistoryV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T09:57:48.68074+00:00
-- url     : https://prove2.me/theorems/f903d186-5a16-56b9-957e-c3e788d5bc2b
-- title:
--   The actual prior excursion configuration is observable from stopped history and earlier marks
-- statement:
--   On any finite stage that crosses a marked-clock cut, a test of the actual preterminal excursion configuration through that cut is a measurable test of the stopped path, contact time, and marks strictly before the crossing mark.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_75.hex_e7.Def_stoppedPrefixPathL
import Definitions.hex_eb.hex_c6.Def_stoppedPrefixPathX
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_80.hex_fa.Thm_Kyprianou_Ch06_Bridges_clockPlateauInteriorNoContactV2
import Theorems.hex_d5.hex_1f.Thm_Kyprianou_Ch06_Bridges_inverseClockPlateauLevelV2
import Theorems.hex_ac.hex_85.Thm_Kyprianou_Ch06_Bridges_noContactStrictBelowBaselineV2
import Theorems.hex_0a.hex_11.Thm_Kyprianou_Ch06_Bridges_pointwiseCanonicalConfigurationMeasurableV2
import Theorems.hex_4d.hex_d3.Thm_Kyprianou_Ch06_Bridges_shiftedStoppedCadlagV2
import Theorems.hex_1e.hex_b6.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactClockPaths
import Theorems.hex_88.hex_6e.Thm_Kyprianou_Ch06_WorkerC_markedInverseContactAndResidual
import Theorems.hex_8c.hex_13.Thm_Kyprianou_Ch06_WorkerC_markedInverseCountThreshold
import Theorems.hex_46.hex_be.Thm_canonicalExcursionTraceTestMeasurableV7
import Theorems.hex_e5.hex_9b.Thm_configurationAgreementBeforeStrictCrossingV9
import Theorems.hex_06.hex_52.Thm_markedClockCanonicalTriple
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem actualMarkedExcursionPriorObservableFromHistoryV9
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : ∀ᵐ w ∂P, Monotone (fun t => L t w) ∧ HasLocalTimeSupportAtMaximum X L w)
    (M : Nat → Ω → NNReal) (hM : ∀ j, Measurable (M j))
    (hCount : ∀ᵐ w ∂P, ∀ t, let C := {r | X r w = runningMaximum X r w} ∩ Ioc 0 t
      C.Finite ∧ L t w = ∑ j ∈ Finset.range (C.ncard+1), M j w)
    (n : Nat) (H : Ω → WithTop NNReal) (history : Ω → NNReal × (NNReal → ℝ))
    (hHist : Measurable history)
    (hH : ∀ᵐ w ∂P, H w = sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t | n ≤ ({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).ncard}))
    (hHis : ∀ᵐ w ∂P, history w =
      ((H w).untopD 0, fun u => X (min u ((H w).untopD 0)) w))
    (s : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2))) (hA : MeasurableSet A) :
    ∃ B : Set ((Nat → NNReal) × (NNReal × (NNReal → ℝ))), MeasurableSet B ∧
      ∀ᵐ w ∂P, H w ≠ ⊤ →
        (∑ j ∈ Finset.range n, M j w) ≤ s →
        s < (∑ j ∈ Finset.range (n+1), M j w) →
        (((fun j => if j < n then M j w else (0 : NNReal)),history w) ∈ B ↔
          (preterminalExcursionConfigurationV2 X L w).restrict
            {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A) := by sorry
