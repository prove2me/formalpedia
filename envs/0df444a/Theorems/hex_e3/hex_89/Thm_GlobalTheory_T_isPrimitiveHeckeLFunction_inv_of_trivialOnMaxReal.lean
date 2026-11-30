-- Prove2me | Theorems.hex_e3.hex_89.Thm_GlobalTheory_T_isPrimitiveHeckeLFunction_inv_of_trivialOnMaxReal
-- name    : GlobalTheory.T.isPrimitiveHeckeLFunction_inv_of_trivialOnMaxReal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:35:04.86844+00:00
-- url     : https://prove2.me/theorems/e3891fcd-b62d-4708-b4fa-14e7ed93852a
-- title:
--   T: is Primitive Hecke LFunction inv of trivial On Max Real
-- statement:
--   The T construction uses the is Primitive Hecke LFunction inv of trivial On Max Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPrimitiveHeckeLFunctionInvOfTrivialOnMaxRealStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPrimitiveHeckeLFunctionInvOfTrivialOnMaxRealStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fb.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveHeckeLFunctionInvOfTrivialOnMaxReal
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveHeckeLFunctionInvOfTrivialOnMaxRealStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isPrimitiveHeckeLFunction_inv_of_trivialOnMaxReal : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (χ : HChar E) (Λ : ℂ → ℂ), TrivOnF χ → IsHeckeL χ Λ → IsHeckeL χ⁻¹ Λ := by sorry
