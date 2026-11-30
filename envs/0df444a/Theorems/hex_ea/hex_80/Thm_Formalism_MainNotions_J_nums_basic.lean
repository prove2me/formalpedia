-- Prove2me | Theorems.hex_ea.hex_80.Thm_Formalism_MainNotions_J_nums_basic
-- name    : Formalism.MainNotions.J.nums_basic
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:51:56.166058+00:00
-- url     : https://prove2.me/theorems/ea80de55-8d09-546b-acb9-d1e49a0f8775
-- title:
--   J: nums basic
-- statement:
--   The J construction uses the nums basic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLo.lean#L44-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLo.lean#L44-L68

import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Definitions.hex_db.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_AlcoveOf
import Definitions.hex_3e.hex_dd.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions

theorem Formalism.MainNotions.J.nums_basic {D : D7} {L : SizeData₂ D} {Cn cL : ℝ} (hcL : 1 ≤ cL) (u : D.what₂.Word) (hN : NumsL D L Cn cL) :
    L.Sc ≤ L.sc.b' ∧ (D.R.N D.R.m : ℝ) ≤ L.sc.b' ∧ 0 < L.sc.b' ∧ L.sc.b' ≤ L.sc.b ∧ 24 * L.sc.x ≤ L.sc.b' := by sorry
