-- Prove2me | Theorems.hex_f6.hex_8d.Thm_Formalism_MainNotions_AuxBlock8_Pf_card_reps_mul_nP_le
-- name    : Formalism.MainNotions.AuxBlock8.Pf.card_reps_mul_nP_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:02:59.904753+00:00
-- url     : https://prove2.me/theorems/f68d367b-c7a0-4467-8b6f-facc5cc99d97
-- title:
--   Pf: card reps mul n P le
-- statement:
--   The Pf construction uses the card reps mul n P le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L259-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L259-L274

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.AuxBlock8.Pf.card_reps_mul_nP_le (X : Inst D L) (p : ℕ) : ((reps X p).card : ℝ) * (nP D p : ℝ) ≤ (D.R.f : ℝ) := by sorry
