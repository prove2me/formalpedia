-- Prove2me | Theorems.hex_e2.hex_b5.Thm_HsVirial_hardSphereNBCRegion_real_volume_le_kappa
-- name    : HsVirial.hardSphereNBCRegion_real_volume_le_kappa
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:31.956997+00:00
-- url     : https://prove2.me/theorems/e2b514b2-bd37-414e-8aa8-b6501633cdd6
-- title:
--   Hs Virial: hard Sphere NBCRegion real volume le kappa
-- statement:
--   The Hs Virial construction uses the hard Sphere NBCRegion real volume le kappa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L1130-L1155
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L1130-L1155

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

theorem HsVirial.hardSphereNBCRegion_real_volume_le_kappa {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    (volume : Measure (HardSphereConfiguration k 3)).real
        (nbcRegion (V := Fin k)
          (hardSphereActiveExact (k := k) (d := 3)) T) ≤
      hardSphereKappa ^ (k - 1) := by sorry
