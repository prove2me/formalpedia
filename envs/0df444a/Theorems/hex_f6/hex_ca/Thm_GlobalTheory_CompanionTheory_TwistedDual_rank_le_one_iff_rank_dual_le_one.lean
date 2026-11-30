-- Prove2me | Theorems.hex_f6.hex_ca.Thm_GlobalTheory_CompanionTheory_TwistedDual_rank_le_one_iff_rank_dual_le_one
-- name    : GlobalTheory.CompanionTheory.TwistedDual.rank_le_one_iff_rank_dual_le_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:55:06.273568+00:00
-- url     : https://prove2.me/theorems/f6ca9b58-8866-5bd5-89b5-50535e74eacc
-- title:
--   Twisted Dual: rank le one iff rank dual le one
-- statement:
--   The Twisted Dual construction uses the rank le one iff rank dual le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EquivariantFunctionalsEqDualAnnihilator.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EquivariantFunctionalsEqDualAnnihilator.lean#L11-L24

import Mathlib
import Definitions.hex_91.hex_f9.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_CuspGenericWhittaker_CuspGeneric
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_db.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EquivariantFunctionalsEqDualAnnihilator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Whit
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwistedDual

theorem GlobalTheory.CompanionTheory.TwistedDual.rank_le_one_iff_rank_dual_le_one (W : Type) [AddCommGroup W] [Module ℂ W] :
    Module.rank ℂ W ≤ 1 ↔ Module.rank ℂ (Module.Dual ℂ W) ≤ 1 := by sorry
