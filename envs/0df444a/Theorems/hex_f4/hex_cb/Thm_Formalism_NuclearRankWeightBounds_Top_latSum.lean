-- Prove2me | Theorems.hex_f4.hex_cb.Thm_Formalism_NuclearRankWeightBounds_Top_latSum
-- name    : Formalism.NuclearRankWeightBounds.Top.latSum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T11:53:06.937626+00:00
-- url     : https://prove2.me/theorems/f4cbe2d6-15c2-4fd4-85af-beb16c36781e
-- title:
--   Top: lat Sum
-- statement:
--   The Top construction uses the lat Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LogSumExpBounds/IsoTransfer.lean#L15-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LogSumExpBounds/IsoTransfer.lean#L15-L15

import Definitions.hex_c7.hex_8b.Def_Formalism_LogSumExpBounds_StatementE
import Definitions.hex_45.hex_4e.Def_Formalism_LogSumExpBounds_CharacterSumPhase_LogSumExpBoundHolds
import Definitions.hex_fd.hex_b6.Def_Formalism_LogSumExpBounds_CharacterSumPhase_NuclearNormBoundHolds
import Definitions.hex_fb.hex_b3.Def_Formalism_LogSumExpBounds_CharacterSumPhase_RankLeOfSupport
import Definitions.hex_96.hex_96.Def_Formalism_LogSumExpBounds_CharacterSumPhase_WeightedOffDiagonalHolds
import Definitions.hex_fa.hex_4a.Def_Formalism_LogSumExpBounds_CharacterSumPhase_KappaModulusHolds
import Definitions.hex_4a.hex_b9.Def_Formalism_LogSumExpBounds_CharacterSumPhase_DetMulDiagonalMulEqSum
import Definitions.hex_39.hex_66.Def_Formalism_LogSumExpBounds_CharacterSumPhase_DescEquivLiftEquiv
import Definitions.hex_97.hex_80.Def_Formalism_LogSumExpBounds_CharacterSumPhase_LatSum
import Definitions.hex_36.hex_4b.Def_Formalism_LogSumExpBounds_CharacterSumPhase_DecayAsm
import Definitions.hex_e1.hex_b1.Def_Formalism_LogSumExpBounds_CharacterSumPhase_ZLiftAsm
import Definitions.hex_90.hex_d5.Def_Formalism_LogSumExpBounds_IsoTransfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.NuclearRankWeightBounds Formalism.NuclearRankWeightBounds.Top

theorem Formalism.NuclearRankWeightBounds.Top.latSum : Formalism.NuclearRankWeightBounds.Z.LatSum := by sorry
