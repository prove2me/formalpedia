-- Prove2me | Theorems.hex_db.hex_b2.Thm_Formalism_MainNotions_DIV_Ev_of_all
-- name    : Formalism.MainNotions.DIV.Ev.of_all
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:05:56.564952+00:00
-- url     : https://prove2.me/theorems/dbb21105-6ce4-5d4a-b9e4-d466c1b80d4d
-- title:
--   Ev: of all
-- statement:
--   The Ev construction uses the of all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ClosedSizeLink/AdmissibleFamilyOfThreshold.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ClosedSizeLink/AdmissibleFamilyOfThreshold.lean#L34-L36

import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions
variable {eps : ℝ} (Fm : FamP eps)
variable {Fm}

theorem Formalism.MainNotions.DIV.Ev.of_all {P : ∀ x, Fm.Ix x → Prop} (h : ∀ x i, P x i) : Ev Fm fun x _ i => P x i := by sorry
