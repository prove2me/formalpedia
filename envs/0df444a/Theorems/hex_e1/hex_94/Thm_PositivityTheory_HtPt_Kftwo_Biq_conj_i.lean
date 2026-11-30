-- Prove2me | Theorems.hex_e1.hex_94.Thm_PositivityTheory_HtPt_Kftwo_Biq_conj_i
-- name    : PositivityTheory.HtPt.Kftwo.Biq.conj_i
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:21:11.039267+00:00
-- url     : https://prove2.me/theorems/e194d47e-a02b-4316-8fc2-646ad39051b9
-- title:
--   Biq: conj i
-- statement:
--   The Biq construction uses the conj i property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHostA.lean#L237-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHostA.lean#L237-L243

import Mathlib
import Definitions.hex_26.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHostA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kftwo
open PositivityTheory.HtPt.Kftwo.Biq
variable {F : Type} [Field F] [CharZero F] {m : ℕ} (B : Biq F m)

theorem PositivityTheory.HtPt.Kftwo.Biq.conj_i (φ : F →+* ℂ) : starRingEnd ℂ (φ B.i) = -φ B.i := by sorry
