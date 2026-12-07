-- Prove2me | Theorems.hex_dc.hex_1c.Thm_GlobalTheory_T_nonempty_classMap_above_lastStep
-- name    : GlobalTheory.T.nonempty_classMap_above_lastStep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:08:13.900482+00:00
-- url     : https://prove2.me/theorems/dc1c128e-5e31-553a-b74a-f7cec837849c
-- title:
--   T: nonempty class Map above last Step
-- statement:
--   The T construction uses the nonempty class Map above last Step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyClassMapAboveLastStepStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyClassMapAboveLastStepStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a7.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyClassMapAboveLastStep
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_70.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyClassMapAboveLastStepStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nonempty_classMap_above_lastStep : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → ∀ (u : B.Word) (a : I.ι) (i : ℕ), B.R.m < i → Nonempty ((I.stp u a i).Cl → (I.stp u I.mu0 i).Cl) := by sorry
