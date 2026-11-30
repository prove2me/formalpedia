-- Prove2me | Theorems.hex_f2.hex_fb.Thm_HsVirial_testSectionRadius_sq
-- name    : HsVirial.testSectionRadius_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:29:43.368998+00:00
-- url     : https://prove2.me/theorems/f2fb6a21-e405-52a1-ad3f-d626903c5992
-- title:
--   Hs Virial: test Section Radius sq
-- statement:
--   The Hs Virial construction uses the test Section Radius sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L106-L123
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L106-L123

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

theorem HsVirial.testSectionRadius_sq (s t : ℝ) :
    testSectionRadius s t ^ 2 =
      min (max 0 (1 - t ^ 2)) (max 0 (1 - (t - s) ^ 2)) := by sorry
