-- Prove2me | Theorems.hex_fe.hex_78.Thm_HsVirial_testClosePairDifferenceRegion_real_volume
-- name    : HsVirial.testClosePairDifferenceRegion_real_volume
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:36:11.192274+00:00
-- url     : https://prove2.me/theorems/fe78af34-d647-53f6-bede-4b2efe30db78
-- title:
--   Hs Virial: test Close Pair Difference Region real volume
-- statement:
--   The Hs Virial construction uses the test Close Pair Difference Region real volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L656-L733
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L656-L733

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.testClosePairDifferenceRegion_real_volume :
    (volume : Measure (HS3 × HS3)).real
        testClosePairDifferenceRegion =
      ∫ d : HS3, (ball (0 : HS3) 1).indicator
        (fun d => hardSphereLens ‖d‖) d := by sorry
