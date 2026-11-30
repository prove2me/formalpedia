-- Prove2me | Theorems.hex_fd.hex_a3.Thm_HsVirial_hardSphereTreeRegion_subset_differenceRegion
-- name    : HsVirial.hardSphereTreeRegion_subset_differenceRegion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:39:47.542865+00:00
-- url     : https://prove2.me/theorems/fda381d7-f99a-5ed1-a922-c221bc8c50b0
-- title:
--   Hs Virial: hard Sphere Tree Region subset difference Region
-- statement:
--   The Hs Virial construction uses the hard Sphere Tree Region subset difference Region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTree.lean#L189-L195
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTree.lean#L189-L195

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

theorem HsVirial.hardSphereTreeRegion_subset_differenceRegion {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    hardSphereTreeRegion T ⊆ hardSphereTreeDifferenceRegion hT := by sorry
