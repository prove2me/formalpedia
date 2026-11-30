-- Prove2me | Theorems.hex_dd.hex_51.Thm_PositivityTheory_KB_MomentRationality_Assem_setLIntegral_preimage_mul_left
-- name    : PositivityTheory.KB.MomentRationality.Assem.setLIntegral_preimage_mul_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:20:41.318568+00:00
-- url     : https://prove2.me/theorems/dd519a1f-aeca-5b71-b4d1-e9e26cf8daf1
-- title:
--   Assem: set LIntegral preimage mul left
-- statement:
--   The Assem construction uses the set LIntegral preimage mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/SetLIntegralPreimageMulLeft.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/SetLIntegralPreimageMulLeft.lean#L32-L36

import Definitions.hex_83.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_InstLCSL
import Definitions.hex_3b.hex_e4.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Unimodular
import Definitions.hex_c7.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_SetLIntegralPreimageMulLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL GroundTheory.Automorphic
open scoped ENNReal Pointwise
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Assem
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]

theorem PositivityTheory.KB.MomentRationality.Assem.setLIntegral_preimage_mul_left (μ : Measure G) [μ.IsMulLeftInvariant] (c : G) (S : Set G)
    (f : G → ℝ≥0∞) : ∫⁻ x in (fun x => c⁻¹ * x) ⁻¹' S, f x ∂μ = ∫⁻ y in S, f (c * y) ∂μ := by sorry
