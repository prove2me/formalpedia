-- Prove2me | Theorems.hex_ec.hex_0e.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_exists_row_reduction
-- name    : GlobalTheory.CompanionTheory.Jp.Hgt.exists_row_reduction
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:56:38.308334+00:00
-- url     : https://prove2.me/theorems/ec0e8b52-3bb2-5f9d-8355-0d62ccaca57d
-- title:
--   Hgt: exists row reduction
-- statement:
--   The Hgt construction uses the exists row reduction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundStatement.lean#L43-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundStatement.lean#L43-L69

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_b0.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundStatement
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
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Hgt
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.Jp.Hgt.exists_row_reduction {k : Type} [Field k] (D : Matrix (Fin n) (Fin n) k) :
    ∃ (P R : GL (Fin n) k) (e : Fin n → k), P.1 * D = diagonal e * R.1 ∧
      Nat.card {j // e j ≠ 0} = D.rank := by sorry
