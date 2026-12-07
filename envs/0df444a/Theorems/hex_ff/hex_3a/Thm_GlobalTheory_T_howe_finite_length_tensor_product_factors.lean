-- Prove2me | Theorems.hex_ff.hex_3a.Thm_GlobalTheory_T_howe_finite_length_tensor_product_factors
-- name    : GlobalTheory.T.howe_finite_length_tensor_product_factors
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:31:14.464515+00:00
-- url     : https://prove2.me/theorems/ff3aebec-af10-5044-bf67-264a8b37079c
-- title:
--   T: howe finite length tensor product factors
-- statement:
--   The T construction uses the howe finite length tensor product factors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HoweFiniteLengthTensorProductFactorsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HoweFiniteLengthTensorProductFactorsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_9e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweFiniteLengthTensorProductFactors
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_cf.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweFiniteLengthTensorProductFactorsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.howe_finite_length_tensor_product_factors : ∀ (T : Type) [Fintype T] [DecidableEq T] (V : T → Type) [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)], ∀ (R S : T → ℕ) (a : ∀ w, Mat (R w) (S w) →ₗ[ℂ] Module.End ℂ (V w)) (C : ∀ w, Submodule ℂ (V w)), (∀ w, Pack (a w) (C w)) → HoweAlg (fun w => actAt w (a w)) (tensAny C) := by sorry
