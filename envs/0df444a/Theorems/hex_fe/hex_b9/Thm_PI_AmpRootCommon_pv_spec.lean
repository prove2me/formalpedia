-- Prove2me | Theorems.hex_fe.hex_b9.Thm_PI_AmpRootCommon_pv_spec
-- name    : PI.AmpRootCommon.pv_spec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:40:01.806574+00:00
-- url     : https://prove2.me/theorems/feb9b2bc-06b1-52b1-ac79-d9ac84c64714
-- title:
--   Amp Root Common: pv spec
-- statement:
--   The Amp Root Common construction uses the pv spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupBasics/PtEntryNeZeroImp.lean#L30-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupBasics/PtEntryNeZeroImp.lean#L30-L50

import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_a3.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_PtEntryNeZeroImp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AmpRootCommon
open Formalism.MainNotions.S

theorem PI.AmpRootCommon.pv_spec : ∀ (bs : List (ℂ × ℕ)), (∀ b ∈ bs, b.1 ≠ 0 ∧ 1 ≤ b.2) → ∀ i, i < (bs.map Prod.snd).sum →
    pv bs i < (bs.map Prod.snd).sum ∧ pv bs (pv bs i) = i ∧ ptEntry bs i (pv bs i) ≠ 0
  := by sorry
