-- Prove2me | Theorems.hex_e0.hex_13.Thm_tiltedRenewalRepresentationInheritsPotentialNonlatticeV1
-- name    : tiltedRenewalRepresentationInheritsPotentialNonlatticeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T18:20:38.707706+00:00
-- url     : https://prove2.me/theorems/e0132e70-4596-563d-b7d8-d9a2d64c9c11
-- title:
--   tiltedRenewalRepresentationInheritsPotentialNonlatticeV1
-- statement:
--   Automatically extracted helper theorem tiltedRenewalRepresentationInheritsPotentialNonlatticeV1 from oversized parent candidate 1ea7ba10ffb01d82f49bfccf63e3d85d6591fc6382f67189684734e7a777f044.
-- source:
--   candidate-decomposition:d2046ece-fa10-5792-87a8-8f39c2f86557:1ea7ba10ffb01d82f49bfccf63e3d85d6591fc6382f67189684734e7a777f044

import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Mathlib
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Kyprianou.Ch06 Kyprianou.Ch05
open scoped Topology

theorem tiltedRenewalRepresentationInheritsPotentialNonlatticeV1
    (U : Measure ℝ) (hU : Kyprianou.Ch05.NonLatticeMeasure U) (ν : ℝ)
    (A : Measure ℝ) [IsProbabilityMeasure A] (hs : A (Iio 0) = 0)
    (hR : Kyprianou.Ch05.renewalMeasure A = Measure.dirac (0:ℝ) +
      U.withDensity (fun y => ENNReal.ofReal (Real.exp (ν*y)))) :
    Kyprianou.Ch05.NonLatticeMeasure A := by sorry
