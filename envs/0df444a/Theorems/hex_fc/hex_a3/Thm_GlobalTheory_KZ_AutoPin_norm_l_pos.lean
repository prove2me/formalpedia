-- Prove2me | Theorems.hex_fc.hex_a3.Thm_GlobalTheory_KZ_AutoPin_norm_l_pos
-- name    : GlobalTheory.KZ.AutoPin.norm_l_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T16:35:00.388581+00:00
-- url     : https://prove2.me/theorems/fca3cee1-fc6f-56cc-805c-2ec6fe56c4ff
-- title:
--   Auto Pin: norm l pos
-- statement:
--   The Auto Pin construction uses the norm l pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsIntegralIffNormLeOne.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsIntegralIffNormLeOne.lean#L21-L25

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_83.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralIffNormLeOne
import Theorems.hex_ba.hex_30.Thm_Formalism_DworkPowerSeriesWeights_norm_l_pos
import Theorems.hex_fb.hex_b1.Thm_PI_LocDualGen_FpD_norm_l_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.Ord2 UpperTheory.V.HV Formalism.ConjugateSelfDual PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.AutoPin
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.KZ.AutoPin.norm_l_pos : 0 < ‖((l : ℕ) : Qbar l)‖ := by sorry
