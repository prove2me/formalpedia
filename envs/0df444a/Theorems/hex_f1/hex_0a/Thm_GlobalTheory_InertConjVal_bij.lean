-- Prove2me | Theorems.hex_f1.hex_0a.Thm_GlobalTheory_InertConjVal_bij
-- name    : GlobalTheory.InertConjVal.bij
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T13:40:52.588068+00:00
-- url     : https://prove2.me/theorems/f10aa40c-4d4b-5069-b453-db90cd5044e0
-- title:
--   Inert Conj Val: bij
-- statement:
--   The Inert Conj Val construction uses the bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationAlgHomEqOfInertPrime.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationAlgHomEqOfInertPrime.lean#L50-L52

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_f4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationAlgHomEqOfInertPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertConjVal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.InertConjVal.bij (σ : E →ₐ[F] E) : Function.Bijective σ := by sorry
