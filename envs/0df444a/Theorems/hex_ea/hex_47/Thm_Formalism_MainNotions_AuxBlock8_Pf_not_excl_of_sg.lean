-- Prove2me | Theorems.hex_ea.hex_47.Thm_Formalism_MainNotions_AuxBlock8_Pf_not_excl_of_sg
-- name    : Formalism.MainNotions.AuxBlock8.Pf.not_excl_of_sg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:54:38.040194+00:00
-- url     : https://prove2.me/theorems/ea473ea5-ab8c-532e-9d59-47fe941316df
-- title:
--   Pf: not excl of sg
-- statement:
--   The Pf construction uses the not excl of sg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L569-L573
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L569-L573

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

theorem Formalism.MainNotions.AuxBlock8.Pf.not_excl_of_sg (p : ℕ) (hsg : IsSg D p) (s : HH D) (e : ℕ) : ¬ Excl D p s e := by sorry
