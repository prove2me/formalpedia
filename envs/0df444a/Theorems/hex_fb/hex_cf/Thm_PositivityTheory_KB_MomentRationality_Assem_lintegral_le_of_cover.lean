-- Prove2me | Theorems.hex_fb.hex_cf.Thm_PositivityTheory_KB_MomentRationality_Assem_lintegral_le_of_cover
-- name    : PositivityTheory.KB.MomentRationality.Assem.lintegral_le_of_cover
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:20:25.14022+00:00
-- url     : https://prove2.me/theorems/fbcfa0ec-262a-5c65-b6a7-cdbb22deba75
-- title:
--   Assem: lintegral le of cover
-- statement:
--   The Assem construction uses the lintegral le of cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/SetLIntegralPreimageMulLeft.lean#L15-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/SetLIntegralPreimageMulLeft.lean#L15-L30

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

theorem PositivityTheory.KB.MomentRationality.Assem.lintegral_le_of_cover (μ : Measure G) [μ.IsMulLeftInvariant] (Γ : Subgroup G) [Countable Γ]
    {F T : Set G} (hF : IsFundamentalDomain Γ F μ) (f : G → ℝ≥0∞) (hf : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x)
    (hT : ∀ x ∈ F, ∃ γ ∈ Γ, γ * x ∈ T) : ∫⁻ x in F, f x ∂μ ≤ ∫⁻ x in T, f x ∂μ := by sorry
