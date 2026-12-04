-- Prove2me | Theorems.hex_f4.hex_97.Thm_GlobalTheory_CompanionTheory_UMod_transfer
-- name    : GlobalTheory.CompanionTheory.UMod.transfer
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:43:03.341143+00:00
-- url     : https://prove2.me/theorems/f497fb5b-12d4-5f34-ad67-e225b76eb71c
-- title:
--   UMod: transfer
-- statement:
--   The UMod construction uses the transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryModelHolds.lean#L88-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryModelHolds.lean#L88-L144

import Mathlib
import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Definitions.hex_c8.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryModelHolds
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_ff.hex_dc.Thm_Formalism_HN_Rerealization_transfer
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace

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

theorem GlobalTheory.CompanionTheory.UMod.transfer {ι J : Type} [Fintype J] [DecidableEq J] (b : J → ι) (A : Matrix J J ℂ)
    (hc : ∀ c : ι → ℂ, Commute A (Matrix.diagonal fun j => c (b j))) :
    ∃ (d : ℕ) (blk : Fin d → ι) (u : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)),
      (∀ c, Commute u (diagOp blk c)) ∧
      (∀ (c : ι → ℂ) (k : ℕ), LinearMap.trace ℂ _ ((u ^ k * diagOp blk c :
          EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
          EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d)) =
        (A ^ k * Matrix.diagonal fun j => c (b j)).trace) ∧
      ∀ (i₀ : ι) (v : J → ℂ), v ≠ 0 → A *ᵥ v = v → (∀ j, v j ≠ 0 → b j = i₀) →
        ∃ v', v' ≠ 0 ∧ u v' = v' ∧ ∀ c, diagOp blk c v' = c i₀ • v' := by sorry
