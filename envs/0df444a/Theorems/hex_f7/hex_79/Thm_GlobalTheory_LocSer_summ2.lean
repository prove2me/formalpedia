-- Prove2me | Theorems.hex_f7.hex_79.Thm_GlobalTheory_LocSer_summ2
-- name    : GlobalTheory.LocSer.summ2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:51:51.075226+00:00
-- url     : https://prove2.me/theorems/f77916f6-91c5-5c0e-8414-9e0e57d8dae4
-- title:
--   Loc Ser: summ2
-- statement:
--   The Loc Ser construction uses the summ2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TwoStepRecursionLocalEulerFactors.lean#L47-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TwoStepRecursionLocalEulerFactors.lean#L47-L53

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_11.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwoStepRecursionLocalEulerFactors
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
open GlobalTheory GlobalTheory.LocSer

theorem GlobalTheory.LocSer.summ2 (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    Summable (fun r : ℕ => ((r : ℝ) + 1) ^ 2 * ρ ^ r) := by sorry
