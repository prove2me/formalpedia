-- Prove2me | Theorems.hex_e1.hex_71.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_partialH_eq_shiftedLpNorm_of_three_le
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.partialH_eq_shiftedLpNorm_of_three_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:12:17.054723+00:00
-- url     : https://prove2.me/theorems/e1717c92-4604-4926-84fb-d05c17aac1cf
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: partial H eq shifted Lp Norm of three le
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the partial H eq shifted Lp Norm of three le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OutsideGradient.lean#L152-L164
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OutsideGradient.lean#L152-L164

import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
import Definitions.hex_fa.hex_38.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OutsideGradient
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume

theorem V7.Stage5AboveTwoLowerS5A2Envelope.partialH_eq_shiftedLpNorm_of_three_le
    (data : LowerCompletionData p d T) {t : ℕ}
    (hp : 1 ≤ p) (hdelta : 0 ≤ data.delta)
    (hxi : ∀ i ≤ t, data.xi i = 1 ∨ data.xi i = -1)
    (hres : ResistingMaximumAt data t)
    (hH : ∀ x, data.partialH t x =
      max (data.partialG t x / 2) (lpNorm p x - 3 / 2))
    {x : Point d} (hx : 3 ≤ lpNorm p x) :
    data.partialH t x = lpNorm p x - 3 / 2 := by sorry
