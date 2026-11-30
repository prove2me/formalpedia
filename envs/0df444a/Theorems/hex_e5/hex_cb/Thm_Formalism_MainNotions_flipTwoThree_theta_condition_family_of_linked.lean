-- Prove2me | Theorems.hex_e5.hex_cb.Thm_Formalism_MainNotions_flipTwoThree_theta_condition_family_of_linked
-- name    : Formalism.MainNotions.flipTwoThree.theta_condition_family_of_linked
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:07:41.210092+00:00
-- url     : https://prove2.me/theorems/e5cb6679-7981-543d-ad1e-6814a44b3df4
-- title:
--   flip Two Three: theta condition family of linked
-- statement:
--   The flip Two Three construction uses the theta condition family of linked property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L115-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L115-L123

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.flipTwoThree.theta_condition_family_of_linked {eps : ℝ} (Fm : FamP eps) (C : ℝ)
    (hfree : ∀ x (i : Fm.Ix x), ThFree (Fm.D x i))
    (hT : ∀ x (i : Fm.Ix x), ExistsTwelfthRootCharacterThetaFamily (Fm.D x i) C) : flipTwoThree.admF2 Fm := by sorry
