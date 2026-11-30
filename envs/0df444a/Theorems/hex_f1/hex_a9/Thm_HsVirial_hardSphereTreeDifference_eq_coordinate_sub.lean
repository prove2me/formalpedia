-- Prove2me | Theorems.hex_f1.hex_a9.Thm_HsVirial_hardSphereTreeDifference_eq_coordinate_sub
-- name    : HsVirial.hardSphereTreeDifference_eq_coordinate_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:39:41.530023+00:00
-- url     : https://prove2.me/theorems/f1a91dcc-5b0e-5be8-825a-7468c2ddadde
-- title:
--   Hs Virial: hard Sphere Tree Difference eq coordinate sub
-- statement:
--   The Hs Virial construction uses the hard Sphere Tree Difference eq coordinate sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTree.lean#L161-L167
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTree.lean#L161-L167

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

theorem HsVirial.hardSphereTreeDifference_eq_coordinate_sub {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k))
    (r : HardSphereConfiguration k 3) (i : Fin (k - 1)) :
    hardSphereTreeDifference hT r i =
      r i - hardSpherePosition r (hardSphereTreeParent hT i) := by sorry
