-- Prove2me | Theorems.hex_f4.hex_03.Thm_GlobalTheory_CompanionTheory_PairMult_HCD_Red_of_low
-- name    : GlobalTheory.CompanionTheory.PairMult.HCD.Red.of_low
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:04:16.708151+00:00
-- url     : https://prove2.me/theorems/f4037e03-bd94-5678-a570-e3a7f4fd84eb
-- title:
--   Red: of low
-- statement:
--   The Red construction uses the of low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L341-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L341-L342

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_c7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.HCD
open Formalism.REAL (GlRel)
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}
variable {lev : Fin n → ℕ}

theorem GlobalTheory.CompanionTheory.PairMult.HCD.Red.of_low {u : FreeAlgebra ℂ (Bool × Fin n × Fin n)} (hu : Low lev u) : Red lev u := by sorry
