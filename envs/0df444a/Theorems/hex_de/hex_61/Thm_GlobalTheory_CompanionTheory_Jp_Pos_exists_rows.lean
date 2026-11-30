-- Prove2me | Theorems.hex_de.hex_61.Thm_GlobalTheory_CompanionTheory_Jp_Pos_exists_rows
-- name    : GlobalTheory.CompanionTheory.Jp.Pos.exists_rows
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:54:19.067579+00:00
-- url     : https://prove2.me/theorems/de614c3d-924c-520f-b959-b9f23ee22291
-- title:
--   Pos: exists rows
-- statement:
--   The Pos construction uses the exists rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositivityStatement.lean#L277-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositivityStatement.lean#L277-L296

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_bd.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositivityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Pos
variable {k : Type} [Field k] [Fintype k] {n : ℕ}

theorem GlobalTheory.CompanionTheory.Jp.Pos.exists_rows (β : Matrix (Fin n) (Fin n) k) (a : ℕ) (h : β.rank ≤ a) :
    ∃ c : Fin a → Fin n → k, ∀ Y : Matrix (Fin n) (Fin n) k, (∀ i, c i ᵥ* Y = 0) → Matrix.trace (Y * β) = 0 := by sorry
