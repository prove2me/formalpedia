-- Prove2me | Theorems.hex_eb.hex_17.Thm_HsVirial_hardSphereTreeDifferencePositionMap_apply
-- name    : HsVirial.hardSphereTreeDifferencePositionMap_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:07.376309+00:00
-- url     : https://prove2.me/theorems/eb178291-4c41-5f04-b177-5eae01705540
-- title:
--   Hs Virial: hard Sphere Tree Difference Position Map apply
-- statement:
--   The Hs Virial construction uses the hard Sphere Tree Difference Position Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L1021-L1033
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L1021-L1033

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

theorem HsVirial.hardSphereTreeDifferencePositionMap_apply {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k))
    (r : HardSphereConfiguration k 3) (i : Fin (k - 1)) :
    hardSphereTreeDifferencePositionMap hT r i =
      hardSphereTreeDifference hT r i := by sorry
