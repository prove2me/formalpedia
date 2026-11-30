-- Prove2me | Theorems.hex_f5.hex_6f.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_partialH_convex_oneLipschitz
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.partialH_convex_oneLipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:01:46.568896+00:00
-- url     : https://prove2.me/theorems/f56f7aee-213f-4c90-819c-20204758dbc5
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: partial H convex one Lipschitz
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the partial H convex one Lipschitz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/ExactPairCompletion.lean#L60-L108
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/ExactPairCompletion.lean#L60-L108

import Definitions.hex_97.hex_41.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_Construction
import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.partialH_convex_oneLipschitz (data : LowerCompletionData p d T)
    {t : ℕ} (hp : 1 ≤ p) (ht : t < T)
    (hsteps : ∀ s < T, (data.xi s = 1 ∨ data.xi s = -1) ∧
      ResistingMaximumAt data s)
    (hH : ∀ x, data.partialH t x =
      max (data.partialG t x / 2) (lpNorm p x - 3 / 2)) :
    O3.IsConvexObjective (data.partialH t) ∧
      IsOneLipschitz p (data.partialH t) := by sorry
