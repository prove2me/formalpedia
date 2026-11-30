-- Prove2me | Theorems.hex_ea.hex_0b.Thm_HsVirial_testPairDifferencePositionMap_apply
-- name    : HsVirial.testPairDifferencePositionMap_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:36:07.306845+00:00
-- url     : https://prove2.me/theorems/ea0b2eb8-2b5b-56d3-be7e-67d58a617455
-- title:
--   Hs Virial: test Pair Difference Position Map apply
-- statement:
--   The Hs Virial construction uses the test Pair Difference Position Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L561-L610
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L561-L610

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

theorem HsVirial.testPairDifferencePositionMap_apply (p : HS3 × HS3) :
    testPairDifferencePositionMap p = (p.2 - p.1, p.1) := by sorry
