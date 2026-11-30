-- Prove2me | Theorems.hex_fb.hex_3d.Thm_GlobalTheory_HeckeFamilyMatrices_CobDim_const_eq_zero
-- name    : GlobalTheory.HeckeFamilyMatrices.CobDim.const_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:08:02.273384+00:00
-- url     : https://prove2.me/theorems/fb3d494f-ff6a-56be-971c-ac366a416fbd
-- title:
--   Cob Dim: const eq zero
-- statement:
--   The Cob Dim construction uses the const eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinrankEichlerShimuraCoboundariesOfGammaLe.lean#L57-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinrankEichlerShimuraCoboundariesOfGammaLe.lean#L57-L73

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_9d.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankEichlerShimuraCoboundariesOfGammaLe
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
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CobDim

theorem GlobalTheory.HeckeFamilyMatrices.CobDim.const_eq_zero {w M : ℕ} (hM : 0 < M) (hw : 1 ≤ w) (c : ℂ) (h : slP w (mat (loU M)) (C c) = C c) : c = 0 := by sorry
