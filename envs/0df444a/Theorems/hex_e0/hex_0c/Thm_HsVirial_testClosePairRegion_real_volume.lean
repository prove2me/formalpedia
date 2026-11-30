-- Prove2me | Theorems.hex_e0.hex_0c.Thm_HsVirial_testClosePairRegion_real_volume
-- name    : HsVirial.testClosePairRegion_real_volume
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:30:00.564678+00:00
-- url     : https://prove2.me/theorems/e00c347c-3bc1-566a-b552-1925e9783017
-- title:
--   Hs Virial: test Close Pair Region real volume
-- statement:
--   The Hs Virial construction uses the test Close Pair Region real volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L825-L838
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L825-L838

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

theorem HsVirial.testClosePairRegion_real_volume :
    (volume : Measure (HS3 × HS3)).real hardSphereClosePairRegion =
      5 * Real.pi ^ 2 / 6 := by sorry
