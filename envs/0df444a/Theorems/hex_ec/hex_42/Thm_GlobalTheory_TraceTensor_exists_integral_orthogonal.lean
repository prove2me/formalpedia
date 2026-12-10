-- Prove2me | Theorems.hex_ec.hex_42.Thm_GlobalTheory_TraceTensor_exists_integral_orthogonal
-- name    : GlobalTheory.TraceTensor.exists_integral_orthogonal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T13:04:34.684714+00:00
-- url     : https://prove2.me/theorems/ec429dc6-84f9-5fa6-92c6-fa62ae9404f0
-- title:
--   Trace Tensor: exists integral orthogonal
-- statement:
--   The Trace Tensor construction uses the exists integral orthogonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCmIntegralAveragingTraceTensor.lean#L16-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCmIntegralAveragingTraceTensor.lean#L16-L38

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_d3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsStarNormLEOfIsCMField
import Definitions.hex_a0.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmIntegralAveragingTraceTensor
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.TraceTensor.exists_integral_orthogonal (σ : E ≃ₐ[ℚ] E) (hσ : ∀ x, σ (σ x) = x) :
    ∃ (n : ℕ) (b : Fin n → 𝓞 E) (e : Module.Basis (Fin n) ℚ E), (∀ i, e i = (b i : E)) ∧
      ∀ i j, i ≠ j → Algebra.trace ℚ E (σ (e i) * e j) = 0 := by sorry
