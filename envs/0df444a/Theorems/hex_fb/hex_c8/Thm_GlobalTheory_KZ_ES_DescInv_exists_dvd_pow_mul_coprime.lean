-- Prove2me | Theorems.hex_fb.hex_c8.Thm_GlobalTheory_KZ_ES_DescInv_exists_dvd_pow_mul_coprime
-- name    : GlobalTheory.KZ.ES.DescInv.exists_dvd_pow_mul_coprime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T22:48:37.790166+00:00
-- url     : https://prove2.me/theorems/fbc884f2-33bd-54a5-abb0-297dfe58509a
-- title:
--   Desc Inv: exists dvd pow mul coprime
-- statement:
--   The Desc Inv construction uses the exists dvd pow mul coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLevelPowPrimeFourthPowerDescent.lean#L28-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLevelPowPrimeFourthPowerDescent.lean#L28-L51

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_b6.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassInvariantDescentCoprimeLevelModPowStatement
import Definitions.hex_ad.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelMulPowOfInvariantModPowStatement
import Definitions.hex_b9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelPowPrimeFourthPowerDescent
import Theorems.hex_88.hex_42.Thm_GlobalTheory_UnRep_SmallMat_exists_dvd_pow_mul_coprime
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.DescInv
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.KZ.ES.DescInv.exists_dvd_pow_mul_coprime (M : ℕ) (hM : 0 < M) :
    ∀ N : ℕ, 0 < N → ∃ e b : ℕ, 0 < b ∧ Nat.Coprime M b ∧ N ∣ M ^ e * b := by sorry
