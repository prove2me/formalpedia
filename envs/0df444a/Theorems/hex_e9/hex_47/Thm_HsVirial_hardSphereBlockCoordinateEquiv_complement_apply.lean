-- Prove2me | Theorems.hex_e9.hex_47.Thm_HsVirial_hardSphereBlockCoordinateEquiv_complement_apply
-- name    : HsVirial.hardSphereBlockCoordinateEquiv_complement_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:49:48.746311+00:00
-- url     : https://prove2.me/theorems/e9472533-4450-5c59-8d8f-d04755b4dc61
-- title:
--   Hs Virial: hard Sphere Block Coordinate Equiv complement apply
-- statement:
--   The Hs Virial construction uses the hard Sphere Block Coordinate Equiv complement apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L38-L42
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L38-L42

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereBlockCoordinateEquiv_complement_apply
    (m q : Nat) (x : Fin (m * 2 + q) → HSPosition 3) (i : Fin q) :
    (hardSphereBlockCoordinateEquiv m q x).2 i =
      x (Fin.natAdd (m * 2) i) := by sorry
