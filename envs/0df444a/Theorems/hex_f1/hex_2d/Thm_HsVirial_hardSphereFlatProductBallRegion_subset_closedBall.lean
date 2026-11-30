-- Prove2me | Theorems.hex_f1.hex_2d.Thm_HsVirial_hardSphereFlatProductBallRegion_subset_closedBall
-- name    : HsVirial.hardSphereFlatProductBallRegion_subset_closedBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:14.051911+00:00
-- url     : https://prove2.me/theorems/f12d1c36-dcb9-5254-bec6-a890f965aea9
-- title:
--   Hs Virial: hard Sphere Flat Product Ball Region subset closed Ball
-- statement:
--   The Hs Virial construction uses the hard Sphere Flat Product Ball Region subset closed Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L1083-L1103
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L1083-L1103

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

theorem HsVirial.hardSphereFlatProductBallRegion_subset_closedBall (n : Nat) :
    hardSphereFlatProductBallRegion n ⊆
      closedBall (0 : Fin n × Fin 3 → ℝ) 1 := by sorry
