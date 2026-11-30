-- Prove2me | Theorems.hex_f2.hex_d3.Thm_HsVirial_measurePreserving_hardSphereScalarShear
-- name    : HsVirial.measurePreserving_hardSphereScalarShear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:40:21.574622+00:00
-- url     : https://prove2.me/theorems/f2d31eec-724b-4350-bbcb-c33c5a776b66
-- title:
--   Hs Virial: measure Preserving hard Sphere Scalar Shear
-- statement:
--   The Hs Virial construction uses the measure Preserving hard Sphere Scalar Shear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTree.lean#L224-L230
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTree.lean#L224-L230

import Definitions.hex_4c.hex_4d.Def_HardSphereFork
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_ad.hex_08.Def_HardSphereTree
set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.measurePreserving_hardSphereScalarShear
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (parent child : ι) (hpc : parent ≠ child) :
    MeasurePreserving (hardSphereScalarShear parent child hpc)
      (volume : Measure (ι → ℝ)) (volume : Measure (ι → ℝ)) := by sorry
