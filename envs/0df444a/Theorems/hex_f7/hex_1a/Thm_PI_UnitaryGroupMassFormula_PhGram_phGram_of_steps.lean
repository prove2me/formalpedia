-- Prove2me | Theorems.hex_f7.hex_1a.Thm_PI_UnitaryGroupMassFormula_PhGram_phGram_of_steps
-- name    : PI.UnitaryGroupMassFormula.PhGram.phGram_of_steps
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T05:39:47.663133+00:00
-- url     : https://prove2.me/theorems/f71a0a44-9f62-4cd0-b87b-bd6a3781a8c8
-- title:
--   Ph Gram: ph Gram of steps
-- statement:
--   The Ph Gram construction uses the ph Gram of steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSubstitutionIntegral/Assemble.lean#L85-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSubstitutionIntegral/Assemble.lean#L85-L93

import Mathlib
import Definitions.hex_2f.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_PhGramOf
import Definitions.hex_86.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_HasSubstGood
import Definitions.hex_30.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_Assemble
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.PhGram
open PI.FglGram
variable {p : ℕ} [Fact p.Prime]

theorem PI.UnitaryGroupMassFormula.PhGram.phGram_of_steps (hE : Expand) (hSF : SumFirst) : PI.FglGram.PhGram := by sorry
