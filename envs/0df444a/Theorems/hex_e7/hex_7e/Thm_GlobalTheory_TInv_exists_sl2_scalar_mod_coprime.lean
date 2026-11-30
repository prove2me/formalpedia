-- Prove2me | Theorems.hex_e7.hex_7e.Thm_GlobalTheory_TInv_exists_sl2_scalar_mod_coprime
-- name    : GlobalTheory.TInv.exists_sl2_scalar_mod_coprime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:46:52.583835+00:00
-- url     : https://prove2.me/theorems/e77e0a31-469d-4196-9434-f10d723a6f5a
-- title:
--   TInv: exists sl2 scalar mod coprime
-- statement:
--   The TInv construction uses the exists sl2 scalar mod coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModularTowerRootOfInvariantTInvariant.lean#L22-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModularTowerRootOfInvariantTInvariant.lean#L22-L51

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_8b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerRootOfInvariantTInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory GlobalTheory.TInv
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue

theorem GlobalTheory.TInv.exists_sl2_scalar_mod_coprime (A₁ A₂ : ℕ) (hcop : Nat.Coprime A₁ A₂) :
    ∃ δ : SL(2, ℤ), (A₁ : ℤ) ∣ δ 0 0 - 1 ∧ (A₁ : ℤ) ∣ δ 1 1 - 1 ∧ ((A₁ : ℤ) * A₂) ∣ δ 1 0 ∧
      ((A₁ : ℤ) * A₂) ∣ δ 0 1 ∧ (A₂ : ℤ) ∣ δ 0 0 + 1 ∧ (A₂ : ℤ) ∣ δ 1 1 + 1 ∧ ((A₁ : ℤ) * A₂) ∣ δ 0 0 - δ 1 1 := by sorry
