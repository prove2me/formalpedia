-- Prove2me | Theorems.hex_f7.hex_4c.Thm_GlobalTheory_CMVal_ObjModel_absNorm_pos
-- name    : GlobalTheory.CMVal.ObjModel.absNorm_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:01:27.736083+00:00
-- url     : https://prove2.me/theorems/f74cc867-7059-5de4-8e24-a8cf0a9b5e7c
-- title:
--   Obj Model: abs Norm pos
-- statement:
--   The Obj Model construction uses the abs Norm pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HasSumZeroOfTwoLe.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HasSumZeroOfTwoLe.lean#L24-L27

import Mathlib
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_f2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfVal
import Definitions.hex_31.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasSumZeroOfTwoLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.ObjModel
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CMVal.ObjModel.absNorm_pos (v : HeightOneSpectrum (𝓞 E)) : (0 : ℝ) < ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) := by sorry
