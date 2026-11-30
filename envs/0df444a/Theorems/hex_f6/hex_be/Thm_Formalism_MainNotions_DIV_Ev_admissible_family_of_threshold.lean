-- Prove2me | Theorems.hex_f6.hex_be.Thm_Formalism_MainNotions_DIV_Ev_admissible_family_of_threshold
-- name    : Formalism.MainNotions.DIV.Ev.admissible_family_of_threshold
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:57:06.714148+00:00
-- url     : https://prove2.me/theorems/f6be77af-3118-576e-9684-7385e662cdaa
-- title:
--   Ev: admissible family of threshold
-- statement:
--   The Ev construction uses the admissible family of threshold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ClosedSizeLink/AdmissibleFamilyOfThreshold.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ClosedSizeLink/AdmissibleFamilyOfThreshold.lean#L30-L32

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

theorem Formalism.MainNotions.DIV.Ev.admissible_family_of_threshold {P : ∀ x, Fm.x1 < x → Fm.Ix x → Prop} (h : ∀ x hx i, P x hx i) : Ev Fm P := by sorry
