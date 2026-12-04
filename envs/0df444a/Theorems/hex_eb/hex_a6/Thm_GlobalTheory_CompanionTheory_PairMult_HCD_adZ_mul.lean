-- Prove2me | Theorems.hex_eb.hex_a6.Thm_GlobalTheory_CompanionTheory_PairMult_HCD_adZ_mul
-- name    : GlobalTheory.CompanionTheory.PairMult.HCD.adZ_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:52:59.33793+00:00
-- url     : https://prove2.me/theorems/eba6ea0b-036e-5405-ba76-c71e624da85b
-- title:
--   HCD: ad Z mul
-- statement:
--   The HCD construction uses the ad Z mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L22-L23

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
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.PairMult.HCD.adZ_mul (Z S T : Module.End ℂ V) : adZ Z (S * T) = adZ Z S * T + S * adZ Z T := by sorry
