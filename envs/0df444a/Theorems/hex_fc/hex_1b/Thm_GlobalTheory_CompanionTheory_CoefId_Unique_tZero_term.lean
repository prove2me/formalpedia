-- Prove2me | Theorems.hex_fc.hex_1b.Thm_GlobalTheory_CompanionTheory_CoefId_Unique_tZero_term
-- name    : GlobalTheory.CompanionTheory.CoefId.Unique.tZero_term
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T17:45:34.281599+00:00
-- url     : https://prove2.me/theorems/fc1ba68e-2c23-4abe-822e-80667a603a64
-- title:
--   Unique: t Zero term
-- statement:
--   The Unique construction uses the t Zero term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScoreRigidityPermEqOne.lean#L44-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScoreRigidityPermEqOne.lean#L44-L54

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

theorem GlobalTheory.CompanionTheory.CoefId.Unique.tZero_term (lev : Fin n → ℕ) (hlev : Monotone lev) (v : Fin n → ℤ)
    (h1 : ∀ a b, lev a < lev b → v b ≤ v a) (h2 : ∀ a b, a < b → lev a = lev b → v a ≤ v b)
    (p : Fin n × Fin n) (hp : p ∈ prs n) :
    (if p ∈ tZero lev then v p.1 else v p.2) = max (v p.1) (v p.2) := by sorry
