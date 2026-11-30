-- Prove2me | Theorems.hex_e0.hex_27.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_lev_iff
-- name    : GlobalTheory.HeckeFamilyMatrices.CosetReps.lev_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:07:09.717803+00:00
-- url     : https://prove2.me/theorems/e027afe5-8d83-4a42-aec0-3d8952be139c
-- title:
--   Coset Reps: lev iff
-- statement:
--   The Coset Reps construction uses the lev iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L12-L15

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

theorem GlobalTheory.HeckeFamilyMatrices.CosetReps.lev_iff (N l : ℕ) (A : SL(2, ℤ)) : A ∈ Lev N l ↔
    ((mat A 0 0 : ℤ) : ZMod N) = 1 ∧ ((mat A 1 1 : ℤ) : ZMod N) = 1 ∧ ((mat A 1 0 : ℤ) : ZMod N) = 0 ∧
      ((mat A 1 0 : ℤ) : ZMod l) = 0 := by sorry
