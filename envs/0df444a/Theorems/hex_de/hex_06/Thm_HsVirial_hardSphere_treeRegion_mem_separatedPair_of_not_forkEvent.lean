-- Prove2me | Theorems.hex_de.hex_06.Thm_HsVirial_hardSphere_treeRegion_mem_separatedPair_of_not_forkEvent
-- name    : HsVirial.hardSphere_treeRegion_mem_separatedPair_of_not_forkEvent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:12.486072+00:00
-- url     : https://prove2.me/theorems/de06f78d-b1f9-5b00-9979-44a18951cbf0
-- title:
--   Hs Virial: hard Sphere tree Region mem separated Pair of not fork Event
-- statement:
--   The Hs Virial construction uses the hard Sphere tree Region mem separated Pair of not fork Event property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereCompound.lean#L122-L151
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereCompound.lean#L122-L151

import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphere_treeRegion_mem_separatedPair_of_not_forkEvent
    {k : Nat} [NeZero k] {r : HardSphereConfiguration k 3}
    {T : Finset (Sym2 (Fin k))} {a b c : Fin k}
    (hr : r ∈ hardSphereTreeRegion T)
    (hf : hardSphereFork T a b c)
    (havoid : r ∉ hardSphereForkEvent T a b c) :
    hardSphereForkRelativePair r a b c ∈ hardSphereSeparatedPairRegion := by sorry
