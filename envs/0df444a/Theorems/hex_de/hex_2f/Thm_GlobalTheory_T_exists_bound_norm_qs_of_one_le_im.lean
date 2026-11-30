-- Prove2me | Theorems.hex_de.hex_2f.Thm_GlobalTheory_T_exists_bound_norm_qs_of_one_le_im
-- name    : GlobalTheory.T.exists_bound_norm_qs_of_one_le_im
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:33:40.945253+00:00
-- url     : https://prove2.me/theorems/de2fb985-7de1-53d2-9055-b0978676807c
-- title:
--   T: exists bound norm qs of one le im
-- statement:
--   The T construction uses the exists bound norm qs of one le im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QsBddAboveOneStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QsBddAboveOneStatement.lean#L13-L14

import Mathlib
import Definitions.hex_8f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QsBddAboveOne
import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_7f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitStripIntegralEqIteratedStatement
import Definitions.hex_33.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumParsevalQExpansionHorizontalLineStatement
import Definitions.hex_0a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionPolyGrowthSummableContinuousStatement
import Definitions.hex_5a.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QsBddAboveOneStatement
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

theorem GlobalTheory.T.exists_bound_norm_qs_of_one_le_im : ∀ (b : ℕ → ℂ), PolyB b → ∃ M : ℝ, ∀ τ : ℍ, 1 ≤ τ.im → ‖qs b τ‖ ≤ M := by sorry
