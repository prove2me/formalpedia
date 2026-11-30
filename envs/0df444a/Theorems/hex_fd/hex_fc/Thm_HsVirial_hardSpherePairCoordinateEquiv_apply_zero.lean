-- Prove2me | Theorems.hex_fd.hex_fc.Thm_HsVirial_hardSpherePairCoordinateEquiv_apply_zero
-- name    : HsVirial.hardSpherePairCoordinateEquiv_apply_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:32:24.46414+00:00
-- url     : https://prove2.me/theorems/fdfc242f-08fa-5b05-813a-c235b12453e1
-- title:
--   Hs Virial: hard Sphere Pair Coordinate Equiv apply zero
-- statement:
--   The Hs Virial construction uses the hard Sphere Pair Coordinate Equiv apply zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L413-L417
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L413-L417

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

theorem HsVirial.hardSpherePairCoordinateEquiv_apply_zero
    (p : HSPosition 3 × HSPosition 3) (a : Fin 3) :
    hardSpherePairCoordinateEquiv p (0, a) = p.1.ofLp a := by sorry
