-- Prove2me | Theorems.hex_f5.hex_6b.Thm_PI_AmpRootCommon_Hpk_apply
-- name    : PI.AmpRootCommon.Hpk_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:33:41.049678+00:00
-- url     : https://prove2.me/theorems/f56ba493-7fd0-4bee-8c5b-0585861a4dc9
-- title:
--   Amp Root Common: Hpk apply
-- statement:
--   The Amp Root Common construction uses the Hpk apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupBasics/FlagMatLower.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupBasics/FlagMatLower.lean#L17-L22

import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_48.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_FlagMatLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.AmpRootCommon
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}

theorem PI.AmpRootCommon.Hpk_apply (i j : Fin (2 * r + k + 1)) :
    Hpk k r i j = if j.val = hτ k r i.val then hs k r i.val else 0 := by sorry
