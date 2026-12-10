-- Prove2me | Theorems.hex_e3.hex_3d.Thm_GlobalTheory_TraceTensor_trace_mul_eq_repr
-- name    : GlobalTheory.TraceTensor.trace_mul_eq_repr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T13:09:38.922485+00:00
-- url     : https://prove2.me/theorems/e33d2771-45b8-58d7-bf73-b688a95a7d0f
-- title:
--   Trace Tensor: trace mul eq repr
-- statement:
--   The Trace Tensor construction uses the trace mul eq repr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCmIntegralAveragingTraceTensor.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCmIntegralAveragingTraceTensor.lean#L40-L48

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_d3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsStarNormLEOfIsCMField
import Definitions.hex_a0.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmIntegralAveragingTraceTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
open NumberField
open GlobalTheory
open GlobalTheory.TraceTensor
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.TraceTensor.trace_mul_eq_repr (σ : E ≃ₐ[ℚ] E) {ι : Type} [Fintype ι] (e : Module.Basis ι ℚ E)
    (ho : ∀ i j, i ≠ j → Algebra.trace ℚ E (σ (e i) * e j) = 0) (y : E) (i : ι) :
    Algebra.trace ℚ E (σ (e i) * y) = e.repr y i * Algebra.trace ℚ E (σ (e i) * e i) := by sorry
