-- Prove2me | Theorems.hex_e5.hex_7e.Thm_GlobalTheory_CMVal_ObjModel_not_isLatSum_empty
-- name    : GlobalTheory.CMVal.ObjModel.not_isLatSum_empty
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:17:47.822655+00:00
-- url     : https://prove2.me/theorems/e57e4f7c-adf6-5e76-b945-d2cfcb29a865
-- title:
--   Obj Model: not is Lat Sum empty
-- statement:
--   The Obj Model construction uses the not is Lat Sum empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HasSumZeroOfTwoLe.lean#L413-L419
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HasSumZeroOfTwoLe.lean#L413-L419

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
variable {I : Type} [Fintype I]

theorem GlobalTheory.CMVal.ObjModel.not_isLatSum_empty (φ : Empty → E →+* ℂ) (k : ℕ) (κ : Empty → ℕ) {L : Set E} (hL : (modUnits L).Infinite) (S : ℂ → ℂ) :
    ¬ IsLatSum φ k κ L S := by sorry
