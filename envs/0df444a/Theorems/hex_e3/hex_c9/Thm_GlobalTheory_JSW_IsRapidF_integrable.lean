-- Prove2me | Theorems.hex_e3.hex_c9.Thm_GlobalTheory_JSW_IsRapidF_integrable
-- name    : GlobalTheory.JSW.IsRapidF.integrable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:28:34.817785+00:00
-- url     : https://prove2.me/theorems/e3c96d6e-117e-5521-b46f-49c73dcb4bfe
-- title:
--   Is Rapid F: integrable
-- statement:
--   The Is Rapid F construction uses the integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableToGLEntry.lean#L133-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableToGLEntry.lean#L133-L153

import Mathlib
import Definitions.hex_84.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MirSet
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableToGLEntry
import Theorems.hex_bb.hex_09.Thm_GlobalTheory_JSW_IsTestInf_integrable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped FourierTransform
open GlobalTheory GlobalTheory.JSW
variable {n : ℕ}

theorem GlobalTheory.JSW.IsRapidF.integrable {X Z : Type} [MeasurableSpace X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {ν : Measure X}
    {k : X → ℂ} {γ : X → GL (Fin n) ℂ} {η : X → Z →L[ℝ] ℝ} (h : IsRapidF ν k γ η) {W : GL (Fin n) ℂ → ℂ}
    (hW : IsModGrowth W) (z : Z) (g : GL (Fin n) ℂ) :
    Integrable (fun x => k x * (𝐞 (η x z) : ℂ) * W (g * γ x)) ν := by sorry
