-- Prove2me | Theorems.hex_f6.hex_57.Thm_GlobalTheory_GamMul_eye_mul_eye_zero
-- name    : GlobalTheory.GamMul.eye_mul_eye_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:05:57.319231+00:00
-- url     : https://prove2.me/theorems/f657fc45-48da-5ceb-af8a-a3406c58b75f
-- title:
--   Gam Mul: eye mul eye zero
-- statement:
--   The Gam Mul construction uses the eye mul eye zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockMatrixValuesUnipotentDiagonal.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockMatrixValuesUnipotentDiagonal.lean#L22-L25

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PutMulPut
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PutLinPack
import Definitions.hex_f9.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixValuesUnipotentDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open GlobalTheory GlobalTheory.GamMul

theorem GlobalTheory.GamMul.eye_mul_eye_zero {R : Type} [CommRing R] (n o₁ o₂ o₃ o₄ b c : ℕ) (h : o₂ + b ≤ o₃ ∨ o₃ + c ≤ o₂) :
    eye R n o₁ o₂ b * eye R n o₃ o₄ c = 0 := by sorry
