-- Prove2me | Theorems.hex_ef.hex_b3.Thm_HsVirial_hardSphereForkPackingMember_oriented_difference
-- name    : HsVirial.hardSphereForkPackingMember_oriented_difference
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:49:11.082825+00:00
-- url     : https://prove2.me/theorems/efb3cb93-1ac7-5d4a-865d-bfeb26d25f6e
-- title:
--   Hs Virial: hard Sphere Fork Packing Member oriented difference
-- statement:
--   The Hs Virial construction uses the hard Sphere Fork Packing Member oriented difference property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L234-L251
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L234-L251

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereForkPackingMember_oriented_difference {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    {hT : T ∈ treeUniverse (V := Fin k)}
    (hP : hardSphereForkPacking T P)
    (i : Fin P.card) (j : Fin 2) (r : HardSphereConfiguration k 3) :
    (if hardSphereForkPackingMemberReversed hT hP i j then
        -hardSphereTreeDifference hT r
          (hardSphereForkPackingMemberIndexFin hT hP (i, j))
      else
        hardSphereTreeDifference hT r
          (hardSphereForkPackingMemberIndexFin hT hP (i, j))) =
      hardSpherePosition r
          (hardSphereForkMemberVertex (P.equivFin.symm i).val j) -
        hardSpherePosition r (P.equivFin.symm i).val.1 := by sorry
