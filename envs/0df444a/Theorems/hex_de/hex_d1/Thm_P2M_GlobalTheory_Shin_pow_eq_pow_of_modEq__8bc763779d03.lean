-- Prove2me | Theorems.hex_de.hex_d1.Thm_P2M_GlobalTheory_Shin_pow_eq_pow_of_modEq__8bc763779d03
-- name    : P2M_GlobalTheory_Shin_pow_eq_pow_of_modEq__8bc763779d03
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:31:05.945549+00:00
-- url     : https://prove2.me/theorems/ded1ae68-d138-5940-b13a-8e8609b7606f
-- title:
--   P2 M Global Theory Shin pow eq pow of mod Eq  8bc763779d03: P2 M Global Theory Shin pow eq pow of mod Eq  8bc763779d03
-- statement:
--   The P2 M Global Theory Shin pow eq pow of mod Eq  8bc763779d03 construction uses the P2 M Global Theory Shin pow eq pow of mod Eq  8bc763779d03 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterGLFiniteFieldEqOfModEq.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterGLFiniteFieldEqOfModEq.lean#L34-L37

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_e9.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_PrimitiveEndClassFunctionZeroOfCharpolyMassZeroStatement
import Definitions.hex_c7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_EndomorphismMassMobiusInverseMonicEqStatement
import Definitions.hex_c0.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InvariantSubspaceMobiusInverseCharpolyLinearEquiStatement
import Definitions.hex_b1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsPrimitiveEndClassFunctionInvariantSubspaceMobiStatement
import Definitions.hex_07.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootPowerSumCharacterAdditiveAndXSubOnePowStatement
import Definitions.hex_ea.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSumMapFrobeniusPowStatement
import Definitions.hex_62.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterGLFiniteFieldEqOfModEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin

theorem P2M_GlobalTheory_Shin_pow_eq_pow_of_modEq__8bc763779d03 {M : Type} [Monoid M] (α : M) (N a b : ℕ) (h : α ^ N = 1)
    (hab : a ≡ b [MOD N]) : α ^ a = α ^ b := by sorry

alias «GlobalTheory».«Shin».«pow_eq_pow_of_modEq'» := P2M_GlobalTheory_Shin_pow_eq_pow_of_modEq__8bc763779d03
