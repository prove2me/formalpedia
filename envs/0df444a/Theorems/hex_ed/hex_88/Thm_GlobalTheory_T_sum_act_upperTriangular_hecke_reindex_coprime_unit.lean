-- Prove2me | Theorems.hex_ed.hex_88.Thm_GlobalTheory_T_sum_act_upperTriangular_hecke_reindex_coprime_unit
-- name    : GlobalTheory.T.sum_act_upperTriangular_hecke_reindex_coprime_unit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T14:25:01.988156+00:00
-- url     : https://prove2.me/theorems/ed887f5b-59e8-57a8-96bd-7512d770e43a
-- title:
--   T: sum act upper Triangular hecke reindex coprime unit
-- statement:
--   The T construction uses the sum act upper Triangular hecke reindex coprime unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumActUpperTriangularHeckeReindexCoprimeUnitStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumActUpperTriangularHeckeReindexCoprimeUnitStatement.lean#L7-L8

import Mathlib
import Definitions.hex_46.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumActUpperTriangularHeckeReindexCoprimeUnit
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_ad.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumActUpperTriangularHeckeReindexCoprimeUnitStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_act_upperTriangular_hecke_reindex_coprime_unit : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (c : X.Fn l), (∀ t : ℤ, X.act l !![1, t; 0, 1] c = c) → ∀ (q : ℕ) (e : ℤ), 0 < q → IsCoprime e (q : ℤ) → ∑ j ∈ Finset.range q, X.act l !![1, (j : ℤ) * e; 0, (q : ℤ)] c = ∑ j ∈ Finset.range q, X.act l !![1, (j : ℤ); 0, (q : ℤ)] c := by sorry
