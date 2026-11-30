-- Prove2me | Theorems.hex_f6.hex_0f.Thm_GlobalTheory_EX_HostVal_o_le
-- name    : GlobalTheory.EX.HostVal.o_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:53:55.232936+00:00
-- url     : https://prove2.me/theorems/f60fe2dc-ad47-40b9-ba0e-038a2afb73c0
-- title:
--   Host Val: o le
-- statement:
--   The Host Val construction uses the o le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/PairRowIffQdRows.lean#L183-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/PairRowIffQdRows.lean#L183-L183

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_c3.hex_3e.Def_Development_AutomorphicArithmetic_WeightCongruences_ProdNegOneZpow
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab NumberField
open GlobalTheory.EX.HostVal
variable {s : Scale} {C8 : ℝ} {R : Ranks} {H : Host R}

theorem GlobalTheory.EX.HostVal.o_le (h : HostVal s C8 H) : (R.o : ℝ) ≤ C8 := by sorry
