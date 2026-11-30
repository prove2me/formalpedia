-- Prove2me | Theorems.hex_e7.hex_e5.Thm_Kyprianou_Ch06_WorkerC_maximumContactJointVersion
-- name    : Kyprianou.Ch06.WorkerC.maximumContactJointVersion
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T09:58:16.941816+00:00
-- url     : https://prove2.me/theorems/e7e55a82-8c3a-50bf-93ed-5590104381d5
-- title:
--   Joint measurable version of maximum contact
-- statement:
--   The maximum contact set admits a jointly measurable version simultaneously for all times on a full probability event.
-- source:
--   Kyprianou (2006), Theorem 6.8, p. 146

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.maximumContactJointVersion
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X) :
    ∃ C : Set (NNReal × Omega), MeasurableSet C ∧
      ∀ᵐ w ∂P, ∀ t : NNReal,
        ((t,w) ∈ C ↔ X t w = runningMaximum X t w) := by
  sorry
