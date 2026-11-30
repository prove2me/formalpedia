-- Prove2me | Theorems.hex_f2.hex_6a.Thm_HsVirial_hardSphereSeparatedPairRegion_flatten_volume
-- name    : HsVirial.hardSphereSeparatedPairRegion_flatten_volume
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:41:46.988128+00:00
-- url     : https://prove2.me/theorems/f26ad9ab-4fb9-53d5-9866-3f98d20b688e
-- title:
--   Hs Virial: hard Sphere Separated Pair Region flatten volume
-- statement:
--   The Hs Virial construction uses the hard Sphere Separated Pair Region flatten volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L512-L520
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L512-L520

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

theorem HsVirial.hardSphereSeparatedPairRegion_flatten_volume :
    (volume : Measure (Fin 2 × Fin 3 → ℝ)).real
        (hardSpherePairCoordinateEquiv '' hardSphereSeparatedPairRegion) =
      (volume : Measure (HSPosition 3 × HSPosition 3)).real
        hardSphereSeparatedPairRegion := by sorry
