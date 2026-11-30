-- Prove2me | Theorems.hex_e2.hex_dd.Thm_GlobalTheory_T_norm_sq_integral_inner_weight_le
-- name    : GlobalTheory.T.norm_sq_integral_inner_weight_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:45:07.489572+00:00
-- url     : https://prove2.me/theorems/e2dda665-e438-5f7e-8392-103a1601cf17
-- title:
--   T: norm sq integral inner weight le
-- statement:
--   The T construction uses the norm sq integral inner weight le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormSqIntegralInnerWeightLeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormSqIntegralInnerWeightLeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_14.hex_16.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormSqIntegralInnerWeightLe
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_20.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormSqIntegralInnerWeightLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_sq_integral_inner_weight_le : ∀ (Ω V : Type) [MeasurableSpace Ω] [NormedAddCommGroup V] [InnerProductSpace ℂ V] (ν : Measure Ω) (f g : Ω → V) (ph : Ω → ℂ), AEStronglyMeasurable f ν → AEStronglyMeasurable g ν → AEStronglyMeasurable ph ν → ENNReal.ofReal (‖∫ x, ⟪f x, ph x • g x⟫_ℂ ∂ν‖ ^ 2) ≤ (∫⁻ x, ENNReal.ofReal (‖ph x‖ ^ 2 * ‖f x‖ ^ 2) ∂ν) * ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂ν := by sorry
