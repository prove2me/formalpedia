-- Prove2me | Theorems.hex_e0.hex_b0.Thm_Formalism_MainNotions_DIV_Ev_of_ge
-- name    : Formalism.MainNotions.DIV.Ev.of_ge
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:41:19.447127+00:00
-- url     : https://prove2.me/theorems/e0b0e507-8973-40ec-9bb1-864ff26b5caf
-- title:
--   Ev: of ge
-- statement:
--   The Ev construction uses the of ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ClosedSizeLink/AdmissibleFamilyOfThreshold.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ClosedSizeLink/AdmissibleFamilyOfThreshold.lean#L38-L41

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

theorem Formalism.MainNotions.DIV.Ev.of_ge {P : ∀ x, Fm.Ix x → Prop} (h : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i, P x i) : Ev Fm fun x _ i => P x i := by sorry
