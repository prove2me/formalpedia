-- Prove2me | Theorems.hex_f8.hex_2f.Thm_HsVirial_testAxis3_sub_axis
-- name    : HsVirial.testAxis3_sub_axis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:31.566787+00:00
-- url     : https://prove2.me/theorems/f82fa580-09e5-58da-8322-21842e2b6d25
-- title:
--   Hs Virial: test Axis3 sub axis
-- statement:
--   The Hs Virial construction uses the test Axis3 sub axis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L74-L81
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L74-L81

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

theorem HsVirial.testAxis3_sub_axis (t s : ℝ) (y : HS2) :
    testAxis3 t y - testAxis3 s 0 = testAxis3 (t - s) y := by sorry
