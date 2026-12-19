-- Prove2me | Theorems.hex_f3.hex_13.Thm_GlobalTheory_KZ_toGQ_diag_nat_one_ent
-- name    : GlobalTheory.KZ.toGQ_diag_nat_one_ent
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T13:27:44.306381+00:00
-- url     : https://prove2.me/theorems/f31300d0-9c84-5dd3-88f5-9c5424e3b9d9
-- title:
--   KZ: to GQ diag nat one ent
-- statement:
--   The KZ construction uses the to GQ diag nat one ent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GalBActDiagNatOneComm.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GalBActDiagNatOneComm.lean#L12-L19

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_68.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlMulToRingEquiv
import Definitions.hex_c2.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalBActDiagNatOneComm
import Theorems.hex_fe.hex_08.Thm_Formalism_FourierDecayAlt_P_B2x6_ent
import Theorems.hex_b3.hex_18.Thm_GlobalTheory_GLp_ParInd_InQ_ent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ

theorem GlobalTheory.KZ.toGQ_diag_nat_one_ent (q : ℕ) (hq : 0 < q) :
    ent (toGQ !![(q : ℤ), 0; 0, 1]) 0 0 = (q : ℚ) ∧ ent (toGQ !![(q : ℤ), 0; 0, 1]) 0 1 = 0 ∧
    ent (toGQ !![(q : ℤ), 0; 0, 1]) 1 0 = 0 ∧ ent (toGQ !![(q : ℤ), 0; 0, 1]) 1 1 = 1 := by sorry
