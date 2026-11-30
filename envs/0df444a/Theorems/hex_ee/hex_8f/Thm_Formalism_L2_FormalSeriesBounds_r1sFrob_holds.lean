-- Prove2me | Theorems.hex_ee.hex_8f.Thm_Formalism_L2_FormalSeriesBounds_r1sFrob_holds
-- name    : Formalism.L2.FormalSeriesBounds.r1sFrob_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:04:06.421382+00:00
-- url     : https://prove2.me/theorems/ee8f39e6-1f17-5609-8bdc-fd959382d51c
-- title:
--   Formal Series Bounds: r1s Frob holds
-- statement:
--   The Formal Series Bounds construction uses the r1s Frob holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffIdentitySelfConjOfFourOpen.lean#L11-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffIdentitySelfConjOfFourOpen.lean#L11-L11

import Definitions.hex_b3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_SumRescaleTySTwo
import Definitions.hex_b9.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_ConstantCoeffUnshiftLogarithm
import Definitions.hex_29.hex_97.Def_Formalism_SharpRestriction_GrowthBounds_R1sExpLowHolds
import Definitions.hex_69.hex_6b.Def_Formalism_LocalToGlobal_CharacterGerms_FrobPowSmul
import Definitions.hex_2a.hex_96.Def_Formalism_LocalToGlobal_CharacterGerms_MmMulSeries
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentitySelfConjOfFourOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds

theorem Formalism.L2.FormalSeriesBounds.r1sFrob_holds : PowerSeriesFrobeniusCongruence := by sorry
