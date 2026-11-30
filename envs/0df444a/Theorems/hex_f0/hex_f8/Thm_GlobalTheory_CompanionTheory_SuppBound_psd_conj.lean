-- Prove2me | Theorems.hex_f0.hex_f8.Thm_GlobalTheory_CompanionTheory_SuppBound_psd_conj
-- name    : GlobalTheory.CompanionTheory.SuppBound.psd_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:22:01.247886+00:00
-- url     : https://prove2.me/theorems/f0f83911-becb-56f8-83b6-5f81cefb64bb
-- title:
--   Supp Bound: psd conj
-- statement:
--   The Supp Bound construction uses the psd conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L65-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L65-L70

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_8e.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceMulConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuppBound
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.SuppBound.psd_conj {A B : Matrix (Fin n) (Fin n) ℂ} (h : (B - A).PosSemidef) (W : Matrix (Fin n) (Fin n) ℂ) :
    (W * B * Wᴴ - W * A * Wᴴ).PosSemidef := by sorry
