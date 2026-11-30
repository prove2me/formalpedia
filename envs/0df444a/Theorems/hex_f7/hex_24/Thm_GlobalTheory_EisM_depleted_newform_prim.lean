-- Prove2me | Theorems.hex_f7.hex_24.Thm_GlobalTheory_EisM_depleted_newform_prim
-- name    : GlobalTheory.EisM.depleted_newform_prim
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:26:34.367291+00:00
-- url     : https://prove2.me/theorems/f7249c09-348b-5250-935c-472115590145
-- title:
--   Eis M: depleted newform prim
-- statement:
--   The Eis M construction uses the depleted newform prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DepletedNewformPrim.lean#L15-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DepletedNewformPrim.lean#L15-L94

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_84.hex_3e.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_Chapter
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_9e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqLinearStructureStatement
import Definitions.hex_a8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspFormCoeffSeqDirichletTwistLevelMulSqStatement
import Definitions.hex_84.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Gamma1CharElementary
import Definitions.hex_bf.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepletedNewformPrim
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
noncomputable section
open GlobalTheory GlobalTheory.EisM

theorem GlobalTheory.EisM.depleted_newform_prim : ∀ (k r : ℕ) (g : Newform k), 1 ≤ k → 2 ≤ r → ∃ χ : DirichletCharacter ℂ (g.M * (g.M * r) ^ 2), Prim k _ χ (fun n => if n.Coprime (g.M * r) then g.a n else 0) ∧ ∀ d : ℕ, d.Coprime (g.M * (g.M * r) ^ 2) → χ d = g.χ d := by sorry
