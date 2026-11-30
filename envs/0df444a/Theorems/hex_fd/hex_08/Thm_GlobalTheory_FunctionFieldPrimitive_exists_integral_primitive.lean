-- Prove2me | Theorems.hex_fd.hex_08.Thm_GlobalTheory_FunctionFieldPrimitive_exists_integral_primitive
-- name    : GlobalTheory.FunctionFieldPrimitive.exists_integral_primitive
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:41:59.547255+00:00
-- url     : https://prove2.me/theorems/fd08d27a-944d-4dc3-8dba-5330caa6a5a6
-- title:
--   Function Field Primitive: exists integral primitive
-- statement:
--   The Function Field Primitive construction uses the exists integral primitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMonicIrreducibleIntegralPrimitiveElement.lean#L14-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMonicIrreducibleIntegralPrimitiveElement.lean#L14-L105

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_88.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMonicIrreducibleIntegralPrimitiveElement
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
open GlobalTheory GlobalTheory.FunctionFieldPrimitive
open Polynomial
open scoped MatrixGroups TensorProduct
open Matrix
open Polynomial

theorem GlobalTheory.FunctionFieldPrimitive.exists_integral_primitive {F : Type} [Field F] [CharZero F]
    {L : Type} [Field L]
    [Algebra F L] (t : L) (ht : Transcendental F t)
    (hfin : FiniteDimensional (IntermediateField.adjoin F {t}) L) :
    ∃ (Φ : Polynomial (Polynomial F)) (ω : L), Φ.Monic ∧ Irreducible Φ ∧
      Φ.eval₂ (Polynomial.aeval t).toRingHom ω = 0 ∧
      ∀ x : L, ∃ Q : Polynomial F, Q ≠ 0 ∧ ∃ R : Polynomial (Polynomial F),
        Polynomial.aeval t Q * x = R.eval₂ (Polynomial.aeval t).toRingHom ω := by sorry
