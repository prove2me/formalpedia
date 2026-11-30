-- Prove2me | Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
-- name    : Formalism.MainNotions.S.LargeEv.and
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T08:03:17.03009+00:00
-- url     : https://prove2.me/theorems/ea6ee3ec-a59c-4ffc-b393-374fac288cd9
-- title:
--   Large Ev: and
-- statement:
--   The Large Ev construction uses the and property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LeSCSCl.lean#L48-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LeSCSCl.lean#L48-L54

import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.MainNotions
variable {eps : ℝ}

theorem Formalism.MainNotions.S.LargeEv.and {Fm : FamP eps} {P Q : ℝ → ℝ → ∀ x, Fm.Ix x → Prop}
    (hP : LargeEv Fm P) (hQ : LargeEv Fm Q) : LargeEv Fm (fun C' Cl x i => P C' Cl x i ∧ Q C' Cl x i) := by sorry
