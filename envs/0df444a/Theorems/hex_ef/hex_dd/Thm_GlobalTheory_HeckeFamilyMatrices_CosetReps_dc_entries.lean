-- Prove2me | Theorems.hex_ef.hex_dd.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_dc_entries
-- name    : GlobalTheory.HeckeFamilyMatrices.CosetReps.dc_entries
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:07:39.412124+00:00
-- url     : https://prove2.me/theorems/efddcb87-349c-5e46-a050-16c0da9c04ec
-- title:
--   Coset Reps: dc entries
-- statement:
--   The Coset Reps construction uses the dc entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L57-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L57-L64

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_38.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CosetReps
open Matrix

theorem GlobalTheory.HeckeFamilyMatrices.CosetReps.dc_entries {N l : ℕ} (p : ℕ) (γ₁ γ₂ : SL(2, ℤ)) (h₁ : γ₁ ∈ Lev N l) (h₂ : γ₂ ∈ Lev N l) :
    (mat γ₁ * dg 1 p * mat γ₂) 0 0 * (mat γ₁ * dg 1 p * mat γ₂) 1 1 -
      (mat γ₁ * dg 1 p * mat γ₂) 0 1 * (mat γ₁ * dg 1 p * mat γ₂) 1 0 = p ∧
    (((mat γ₁ * dg 1 p * mat γ₂) 0 0 : ℤ) : ZMod N) = 1 ∧
    (((mat γ₁ * dg 1 p * mat γ₂) 1 0 : ℤ) : ZMod N) = 0 ∧
    (((mat γ₁ * dg 1 p * mat γ₂) 1 0 : ℤ) : ZMod l) = 0 := by sorry
