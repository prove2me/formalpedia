-- Prove2me | Theorems.hex_eb.hex_3f.Thm_HsVirial_hardSphereTreeParent_index_lt
-- name    : HsVirial.hardSphereTreeParent_index_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:31:50.820942+00:00
-- url     : https://prove2.me/theorems/eb3f4904-3020-4c6b-87d7-effecf175265
-- title:
--   Hs Virial: hard Sphere Tree Parent index lt
-- statement:
--   The Hs Virial construction uses the hard Sphere Tree Parent index lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTree.lean#L133-L151
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTree.lean#L133-L151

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

theorem HsVirial.hardSphereTreeParent_index_lt {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k))
    (i : Fin (k - 1))
    (hp : hardSphereTreeParent hT i ≠ 0) :
    @LT.lt (Fin (k - 1)) (hardSphereTreeIndexOrder T hT).toLT
      (hardSphereFreeIndex (hardSphereTreeParent hT i) hp) i := by sorry
