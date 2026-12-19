-- Prove2me | Theorems.hex_f3.hex_23.Thm_GlobalTheory_SmallMat_norm_natCast_le_one
-- name    : GlobalTheory.SmallMat.norm_natCast_le_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T12:30:46.976599+00:00
-- url     : https://prove2.me/theorems/f3233bc0-5311-5ee2-a0d6-b1a25918dc67
-- title:
--   Small Mat: norm nat Cast le one
-- statement:
--   The Small Mat construction uses the norm nat Cast le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormNatCastLeOne.lean#L55-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormNatCastLeOne.lean#L55-L55

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormNatCastLeOne
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.ConjugateSelfDual
open scoped Matrix
open GlobalTheory GlobalTheory.SmallMat
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.SmallMat.norm_natCast_le_one (b : ℕ) : ‖(b : Qbar l)‖ ≤ 1 := by sorry
