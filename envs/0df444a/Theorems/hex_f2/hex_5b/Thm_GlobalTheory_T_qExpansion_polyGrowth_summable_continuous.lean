-- Prove2me | Theorems.hex_f2.hex_5b.Thm_GlobalTheory_T_qExpansion_polyGrowth_summable_continuous
-- name    : GlobalTheory.T.qExpansion_polyGrowth_summable_continuous
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:03:16.619439+00:00
-- url     : https://prove2.me/theorems/f25b16f2-eaf5-5d5c-9704-aa58f7d1fe2a
-- title:
--   T: q Expansion poly Growth summable continuous
-- statement:
--   The T construction uses the q Expansion poly Growth summable continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QExpansionPolyGrowthSummableContinuousStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QExpansionPolyGrowthSummableContinuousStatement.lean#L9-L10

import Mathlib
import Definitions.hex_9f.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionPolyGrowthSummableContinuous
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_0a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionPolyGrowthSummableContinuousStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.qExpansion_polyGrowth_summable_continuous : ∀ a : ℕ → ℂ, PolyB a → (∀ τ : ℍ, Summable fun n : ℕ => ‖a n * cexp (2 * π * Complex.I * n * τ)‖) ∧ Continuous (qs a) := by sorry
