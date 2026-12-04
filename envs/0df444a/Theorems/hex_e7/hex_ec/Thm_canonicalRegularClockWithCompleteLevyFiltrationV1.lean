-- Prove2me | Theorems.hex_e7.hex_ec.Thm_canonicalRegularClockWithCompleteLevyFiltrationV1
-- name    : canonicalRegularClockWithCompleteLevyFiltrationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:12:44.333971+00:00
-- url     : https://prove2.me/theorems/e7ece288-ea37-52ac-813d-8a7bef5f6962
-- title:
--   Canonical regular maximum clock on a complete natural Lévy filtration
-- statement:
--   On a complete sample space and for a real Lévy process regular for the closed upper half-line, a completed natural filtration simultaneously carries the chronological path and the continuous admissible maximum clock.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Theorems.hex_bb.hex_78.Thm_completedNaturalFiltrationFutureRectanglesV1
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_f7.hex_db.Thm_Kyprianou_Ch06_continuousOrMarkedLocalTimeAtMaximumV2
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_31.hex_9c.Thm_Kyprianou_Ch03_completedNaturalCoordinateAdaptedV1
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Filter Set ProbabilityTheory Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem canonicalRegularClockWithCompleteLevyFiltrationV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hRegular : IsRegularFor P X 0 (Ici 0)) :
    ∃ (F : Filtration NNReal (inferInstance : MeasurableSpace Omega)) (L : NNReal → Omega → NNReal),
      Kyprianou.Ch03.IsCompletedNaturalFiltration P (fun t w => if t = 0 then 0 else X t w) F ∧
      IsAdmissibleLocalTimeAtMaximum P (fun t => F t) X L ∧
      (∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0) ∧
      (∀ t A, P A = 0 → @MeasurableSet Omega (F t) A) ∧
      (∀ t, @Measurable Omega Real (F t) inferInstance (X t)) := by sorry
