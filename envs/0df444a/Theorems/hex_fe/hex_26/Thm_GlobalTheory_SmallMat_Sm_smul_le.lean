-- Prove2me | Theorems.hex_fe.hex_26.Thm_GlobalTheory_SmallMat_Sm_smul_le
-- name    : GlobalTheory.SmallMat.Sm.smul_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T10:57:56.241805+00:00
-- url     : https://prove2.me/theorems/fe2684e8-15ea-5271-a53a-c033f58dc341
-- title:
--   Sm: smul le
-- statement:
--   The Sm construction uses the smul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormNatCastLeOne.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormNatCastLeOne.lean#L40-L42

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormNatCastLeOne
import Theorems.hex_dd.hex_86.Thm_Formalism_L2_Col_IsInertNbr_smul_le
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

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

theorem GlobalTheory.SmallMat.Sm.smul_le {ε : ℝ} {M : Matrix (Fin 2) (Fin 2) (Qbar l)} (hM : Sm ε M) (hε : 0 ≤ ε) {a : Qbar l} (ha : ‖a‖ ≤ 1) :
    Sm ε (a • M) := by sorry
