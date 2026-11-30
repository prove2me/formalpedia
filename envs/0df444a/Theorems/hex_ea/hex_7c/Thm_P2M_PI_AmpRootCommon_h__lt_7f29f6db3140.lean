-- Prove2me | Theorems.hex_ea.hex_7c.Thm_P2M_PI_AmpRootCommon_h__lt_7f29f6db3140
-- name    : P2M_PI_AmpRootCommon_h__lt_7f29f6db3140
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:39:49.498127+00:00
-- url     : https://prove2.me/theorems/ea7c714e-ee25-54b2-ad26-74d411a62d91
-- title:
--   P2 M PI Amp Root Common h  lt 7f29f6db3140: P2 M PI Amp Root Common h  lt 7f29f6db3140
-- statement:
--   The P2 M PI Amp Root Common h  lt 7f29f6db3140 construction uses the P2 M PI Amp Root Common h  lt 7f29f6db3140 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupBasics/FlagMatLower.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupBasics/FlagMatLower.lean#L24-L26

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

theorem P2M_PI_AmpRootCommon_h__lt_7f29f6db3140 (i : ℕ) (hi : i < 2 * r + k + 1) : hτ k r i < 2 * r + k + 1 := by sorry

alias «PI».«AmpRootCommon».«hτ_lt» := P2M_PI_AmpRootCommon_h__lt_7f29f6db3140
