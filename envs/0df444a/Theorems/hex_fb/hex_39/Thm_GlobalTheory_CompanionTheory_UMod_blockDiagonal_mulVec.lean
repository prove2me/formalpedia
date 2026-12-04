-- Prove2me | Theorems.hex_fb.hex_39.Thm_GlobalTheory_CompanionTheory_UMod_blockDiagonal_mulVec
-- name    : GlobalTheory.CompanionTheory.UMod.blockDiagonal_mulVec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:43:09.845479+00:00
-- url     : https://prove2.me/theorems/fb399e2b-3d4c-5cd0-90af-6a74b9a5db57
-- title:
--   UMod: block Diagonal mul Vec
-- statement:
--   The UMod construction uses the block Diagonal mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryModelHolds.lean#L158-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryModelHolds.lean#L158-L166

import Mathlib
import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Definitions.hex_c8.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryModelHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory.Rg.BcB.F.Eig
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UMod

theorem GlobalTheory.CompanionTheory.UMod.blockDiagonal_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] {κ : ι → Type}
    [∀ i, Fintype (κ i)] (T : ∀ i, Matrix (κ i) (κ i) ℂ) (v : (Σ i, κ i) → ℂ) (i : ι) (α : κ i) :
    (Matrix.blockDiagonal' T *ᵥ v) ⟨i, α⟩ = (T i *ᵥ fun β => v ⟨i, β⟩) α := by sorry
