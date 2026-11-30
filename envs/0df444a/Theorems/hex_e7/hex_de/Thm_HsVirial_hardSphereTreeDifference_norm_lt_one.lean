-- Prove2me | Theorems.hex_e7.hex_de.Thm_HsVirial_hardSphereTreeDifference_norm_lt_one
-- name    : HsVirial.hardSphereTreeDifference_norm_lt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:27:12.438838+00:00
-- url     : https://prove2.me/theorems/e7de7c3b-08f7-50ed-940e-f0bdadc29c58
-- title:
--   Hs Virial: hard Sphere Tree Difference norm lt one
-- statement:
--   The Hs Virial construction uses the hard Sphere Tree Difference norm lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTree.lean#L169-L180
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTree.lean#L169-L180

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

theorem HsVirial.hardSphereTreeDifference_norm_lt_one {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k))
    {r : HardSphereConfiguration k 3}
    (hr : r ∈ hardSphereTreeRegion T) (i : Fin (k - 1)) :
    ‖hardSphereTreeDifference hT r i‖ < (1 : ℝ) := by sorry
