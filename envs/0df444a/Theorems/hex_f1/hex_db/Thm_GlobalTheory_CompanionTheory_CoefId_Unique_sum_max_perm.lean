-- Prove2me | Theorems.hex_f1.hex_db.Thm_GlobalTheory_CompanionTheory_CoefId_Unique_sum_max_perm
-- name    : GlobalTheory.CompanionTheory.CoefId.Unique.sum_max_perm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T17:45:34.543392+00:00
-- url     : https://prove2.me/theorems/f1db15e9-a777-5f7d-9e22-629133eeacf6
-- title:
--   Unique: sum max perm
-- statement:
--   The Unique construction uses the sum max perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScoreRigidityPermEqOne.lean#L84-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScoreRigidityPermEqOne.lean#L84-L93

import Mathlib
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_0b.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScoreRigidityPermEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.CompanionTheory.CoefId
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefId GlobalTheory.CompanionTheory.CoefId.Unique
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.CoefId.Unique.sum_max_perm (σ : Equiv.Perm (Fin n)) (v : Fin n → ℤ) :
    ∑ p ∈ prs n, max (v (σ p.1)) (v (σ p.2)) = ∑ p ∈ prs n, max (v p.1) (v p.2) := by sorry
