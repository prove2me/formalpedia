-- Prove2me | Theorems.hex_ee.hex_0e.Thm_GlobalTheory_PrinTwo_TransStable_val_le_iff
-- name    : GlobalTheory.PrinTwo.TransStable.val_le_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:59:20.60673+00:00
-- url     : https://prove2.me/theorems/ee0e5e63-7600-4c4f-9e93-8b09aa5258be
-- title:
--   Trans Stable: val le iff
-- statement:
--   The Trans Stable construction uses the val le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RadialElementDifferenceExists.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RadialElementDifferenceExists.lean#L19-L22

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RadialElementDifferenceExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.TransStable
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PrinTwo.TransStable.val_le_iff {x y : k} (hx : x ≠ 0) (hy : y ≠ 0) :
    valuation k x ≤ valuation k y ↔ ex x ≤ ex y := by sorry
