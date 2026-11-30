-- Prove2me | Theorems.hex_e9.hex_4b.Thm_GlobalTheory_Hk_dia_cuspForm
-- name    : GlobalTheory.Hk.dia_cuspForm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:08:34.574127+00:00
-- url     : https://prove2.me/theorems/e94b4650-c048-555f-a099-53e6048bc481
-- title:
--   Hk: dia cusp Form
-- statement:
--   The Hk construction uses the dia cusp Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DiamondOperatorOfMatrixCuspFormGamma1InterGamma0.lean#L52-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DiamondOperatorOfMatrixCuspFormGamma1InterGamma0.lean#L52-L80

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_f2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondOperatorOfMatrixCuspFormGamma1InterGamma0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.Hk
open scoped Pointwise

theorem GlobalTheory.Hk.dia_cuspForm : ∀ (N l : ℕ) (k d : ℤ) (σ : SL(2, ℤ)), 0 < N → GlobalTheory.Hk.IsDia N l d σ →
    ∀ f : CuspForm (GlobalTheory.Hk.lev N l) k, ∃ g : CuspForm (GlobalTheory.Hk.lev N l) k, ⇑g = GlobalTheory.Hk.dia k σ ⇑f := by sorry
