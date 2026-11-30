-- Prove2me | Theorems.hex_e9.hex_14.Thm_GlobalTheory_Hk_heckeT_dia_comm
-- name    : GlobalTheory.Hk.heckeT_dia_comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:08:32.234127+00:00
-- url     : https://prove2.me/theorems/e9141dbd-8ec7-511b-b520-2e186c1e7564
-- title:
--   Hk: hecke T dia comm
-- statement:
--   The Hk construction uses the hecke T dia comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorCommutesDiamond.lean#L260-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorCommutesDiamond.lean#L260-L271

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_39.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulOfDetZero
import Definitions.hex_54.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamond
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
noncomputable section

theorem GlobalTheory.Hk.heckeT_dia_comm : ∀ (N l q : ℕ) (k d : ℤ) (σ ρ : SL(2, ℤ)), 0 < N → q.Prime → ¬ q ∣ N * l →
    GlobalTheory.Hk.IsDia N l q σ → GlobalTheory.Hk.IsDia N l d ρ → ∀ f : ModularForm (GlobalTheory.Hk.lev N l) k,
    GlobalTheory.Hk.heckeT k q σ (GlobalTheory.Hk.dia k ρ ⇑f) = GlobalTheory.Hk.dia k ρ (GlobalTheory.Hk.heckeT k q σ ⇑f) := by sorry
