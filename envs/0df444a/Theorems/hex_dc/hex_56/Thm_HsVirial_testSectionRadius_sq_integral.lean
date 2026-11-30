-- Prove2me | Theorems.hex_dc.hex_56.Thm_HsVirial_testSectionRadius_sq_integral
-- name    : HsVirial.testSectionRadius_sq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:51.977578+00:00
-- url     : https://prove2.me/theorems/dc569acb-00e4-5e34-95db-c9736b9f2ea8
-- title:
--   Hs Virial: test Section Radius sq integral
-- statement:
--   The Hs Virial construction uses the test Section Radius sq integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L224-L260
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L224-L260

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

theorem HsVirial.testSectionRadius_sq_integral (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∫ t : ℝ, testSectionRadius s t ^ 2) =
      (∫ t in (s - 1)..(s / 2), 1 - (t - s) ^ 2) +
      (∫ t in (s / 2)..1, 1 - t ^ 2) := by sorry
