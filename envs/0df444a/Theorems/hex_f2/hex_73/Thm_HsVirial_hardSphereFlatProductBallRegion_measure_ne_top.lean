-- Prove2me | Theorems.hex_f2.hex_73.Thm_HsVirial_hardSphereFlatProductBallRegion_measure_ne_top
-- name    : HsVirial.hardSphereFlatProductBallRegion_measure_ne_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:29:06.272035+00:00
-- url     : https://prove2.me/theorems/f273a0be-3468-5e38-a9f5-95ee4757be21
-- title:
--   Hs Virial: hard Sphere Flat Product Ball Region measure ne top
-- statement:
--   The Hs Virial construction uses the hard Sphere Flat Product Ball Region measure ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L1105-L1112
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L1105-L1112

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereFlatProductBallRegion_measure_ne_top (n : Nat) :
    (volume : Measure (Fin n × Fin 3 → ℝ))
        (hardSphereFlatProductBallRegion n) ≠ ∞ := by sorry
