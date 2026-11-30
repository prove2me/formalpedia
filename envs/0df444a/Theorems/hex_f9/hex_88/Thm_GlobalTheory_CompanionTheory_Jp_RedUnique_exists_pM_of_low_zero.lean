-- Prove2me | Theorems.hex_f9.hex_88.Thm_GlobalTheory_CompanionTheory_Jp_RedUnique_exists_pM_of_low_zero
-- name    : GlobalTheory.CompanionTheory.Jp.RedUnique.exists_pM_of_low_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:54:28.709139+00:00
-- url     : https://prove2.me/theorems/f9889c47-628a-5ac7-ab22-c3d1ebab3537
-- title:
--   Red Unique: exists p M of low zero
-- statement:
--   The Red Unique construction uses the exists p M of low zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReductionUniqueUpToParabolic.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReductionUniqueUpToParabolic.lean#L9-L20

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e4.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReductionUniqueUpToParabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.RedUnique

theorem GlobalTheory.CompanionTheory.Jp.RedUnique.exists_pM_of_low_zero {k : Type} [Field k] {n : ℕ} (g : GL (Ix n) k)
    (hg : g.1.toBlocks₂₁ = 0) :
    ∃ (a d : GL (Fin n) k) (b : Matrix (Fin n) (Fin n) k), g = pM a d b := by sorry
