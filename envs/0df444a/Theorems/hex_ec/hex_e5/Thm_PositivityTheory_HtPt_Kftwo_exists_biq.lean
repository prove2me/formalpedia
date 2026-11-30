-- Prove2me | Theorems.hex_ec.hex_e5.Thm_PositivityTheory_HtPt_Kftwo_exists_biq
-- name    : PositivityTheory.HtPt.Kftwo.exists_biq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:23:51.973307+00:00
-- url     : https://prove2.me/theorems/ece5b8f9-2e9e-566e-ae40-0286e648e7c5
-- title:
--   Kftwo: exists biq
-- statement:
--   The Kftwo construction uses the exists biq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHostA.lean#L67-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHostA.lean#L67-L101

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
variable (m : ℕ)
attribute [local simp] QuadraticAlgebra.re_one QuadraticAlgebra.im_one

theorem PositivityTheory.HtPt.Kftwo.exists_biq (hp : (4 * m - 1).Prime) :
    ∃ (F : Type) (_ : Field F) (_ : CharZero F), Nonempty (Biq F m) := by sorry
