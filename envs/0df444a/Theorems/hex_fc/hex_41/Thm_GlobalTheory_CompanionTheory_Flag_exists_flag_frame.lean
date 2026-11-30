-- Prove2me | Theorems.hex_fc.hex_41.Thm_GlobalTheory_CompanionTheory_Flag_exists_flag_frame
-- name    : GlobalTheory.CompanionTheory.Flag.exists_flag_frame
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:55:21.648991+00:00
-- url     : https://prove2.me/theorems/fc4113f2-e93d-566f-b6b8-50a9a6be7da0
-- title:
--   Flag: exists flag frame
-- statement:
--   The Flag construction uses the exists flag frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagOrthonormalAdaptedBasis.lean#L69-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagOrthonormalAdaptedBasis.lean#L69-L168

import Mathlib
import Definitions.hex_52.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicSplitTorusIwasawaUnitaryGroup
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagOrthonormalAdaptedBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Flag

theorem GlobalTheory.CompanionTheory.Flag.exists_flag_frame : ∀ {n a : ℕ} (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)), W 0 = ⊥ →
    Monotone W → ∃ (D : ℕ) (C : Matrix (Fin n) (Fin D) ℂ) (τ : Fin D → ℕ), Cᴴ * C = 1 ∧
      Monotone τ ∧ (∀ c, τ c < a) ∧ ∀ (i : Fin (a + 1)) (y : Fin n → ℂ),
        y ∈ W i ↔ ∃ v : Fin D → ℂ, y = C *ᵥ v ∧ ∀ c, (i : ℕ) ≤ τ c → v c = 0 := by sorry
