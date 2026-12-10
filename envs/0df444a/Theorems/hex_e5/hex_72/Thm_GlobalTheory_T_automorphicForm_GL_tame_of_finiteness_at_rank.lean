-- Prove2me | Theorems.hex_e5.hex_72.Thm_GlobalTheory_T_automorphicForm_GL_tame_of_finiteness_at_rank
-- name    : GlobalTheory.T.automorphicForm_GL_tame_of_finiteness_at_rank
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T09:27:08.143964+00:00
-- url     : https://prove2.me/theorems/e5722bcf-368a-5000-90ac-5c8f54a2b2c4
-- title:
--   T: automorphic Form GL tame of finiteness at rank
-- statement:
--   The T construction uses the automorphic Form GL tame of finiteness at rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicFormGLTameOfFinitenessAtRankStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicFormGLTameOfFinitenessAtRankStatement.lean#L8-L9

import Mathlib
import Definitions.hex_1e.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormGLTameOfFinitenessAtRank
import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrowthOfTame
import Definitions.hex_76.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormGLTameOfFinitenessAtRankStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.automorphicForm_GL_tame_of_finiteness_at_rank : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (n : ℕ), (∀ (L' : Subgroup (GL (Fin n) (Af E))), IsOpen (L' : Set (GL (Fin n) (Af E))) → ∀ W' : Submodule ℂ (Kinf E n → ℂ), FiniteDimensional ℂ W' → ∀ X' : Set (Module.End ℂ (Sm E n) → ℂ), X'.Finite → ∀ N' : ℕ, FiniteDimensional ℂ (Submodule.span ℂ (GlobalTheory.HCF.formsGL E n L' W' X' N'))) → ∀ φ : Sm E n, IsAutForm φ → φ ∈ GlobalTheory.AutGrowth.tame E n := by sorry
