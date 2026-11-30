-- Prove2me | Theorems.hex_f5.hex_ab.Thm_PositivityTheory_HtPt_Kftwo_Biq_integral_map
-- name    : PositivityTheory.HtPt.Kftwo.Biq.integral_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:13:01.412373+00:00
-- url     : https://prove2.me/theorems/f5ab6fc8-1afd-4950-b3de-79e6ba517013
-- title:
--   Biq: integral map
-- statement:
--   The Biq construction uses the integral map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHostA.lean#L118-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHostA.lean#L118-L118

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
omit [CharZero F]

theorem PositivityTheory.HtPt.Kftwo.Biq.integral_map {x : F} (f : F →+* F) (h : IsIntegral ℤ x) : IsIntegral ℤ (f x) := by sorry
