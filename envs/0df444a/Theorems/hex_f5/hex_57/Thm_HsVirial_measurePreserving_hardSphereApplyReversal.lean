-- Prove2me | Theorems.hex_f5.hex_57.Thm_HsVirial_measurePreserving_hardSphereApplyReversal
-- name    : HsVirial.measurePreserving_hardSphereApplyReversal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:50:30.370776+00:00
-- url     : https://prove2.me/theorems/f557bfca-8ea8-5e41-86c0-56c6ad0b1389
-- title:
--   Hs Virial: measure Preserving hard Sphere Apply Reversal
-- statement:
--   The Hs Virial construction uses the measure Preserving hard Sphere Apply Reversal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L478-L486
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L478-L486

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.measurePreserving_hardSphereApplyReversal (reverse : Bool) :
    MeasurePreserving (hardSphereApplyReversal reverse)
      (volume : Measure (HSPosition 3))
      (volume : Measure (HSPosition 3)) := by sorry
