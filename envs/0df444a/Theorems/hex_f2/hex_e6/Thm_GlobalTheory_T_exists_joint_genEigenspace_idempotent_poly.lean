-- Prove2me | Theorems.hex_f2.hex_e6.Thm_GlobalTheory_T_exists_joint_genEigenspace_idempotent_poly
-- name    : GlobalTheory.T.exists_joint_genEigenspace_idempotent_poly
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:19:36.866743+00:00
-- url     : https://prove2.me/theorems/f2e6b353-6c79-4a7f-bb9b-0cb8d1a05b91
-- title:
--   T: exists joint gen Eigenspace idempotent poly
-- statement:
--   The T construction uses the exists joint gen Eigenspace idempotent poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsJointGenEigenspaceIdempotentPolyStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsJointGenEigenspaceIdempotentPolyStatement.lean#L8-L9

import Mathlib
import Definitions.hex_49.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsJointGenEigenspaceIdempotentPoly
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_45.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsJointGenEigenspaceIdempotentPolyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_joint_genEigenspace_idempotent_poly : ∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] (Z B : Submodule K V) (ι : Type) (S : ι → Prop) (T : ι → Module.End K V) (lam : ι → K), B ≤ Z → FiniteDimensional K Z → (∀ t, S t → ∀ z ∈ Z, T t z ∈ Z) → (∀ t, S t → ∀ z ∈ B, T t z ∈ B) → (∀ t t', S t → S t' → ∀ z ∈ Z, T t (T t' z) - T t' (T t z) ∈ B) → (∀ z ∈ Z, ∀ n : ℕ, (∀ t, S t → ((T t - lam t • 1) ^ n) z ∈ B) → ∀ t, S t → (T t - lam t • 1) z ∈ B) → ∃ P ∈ Algebra.adjoin K (FreeAlgebra.ι K '' {t | S t}), FreeAlgebra.lift K lam P = 1 ∧ ∀ z ∈ Z, ∀ t, S t → (T t - lam t • 1) (FreeAlgebra.lift K T P z) ∈ B := by sorry
