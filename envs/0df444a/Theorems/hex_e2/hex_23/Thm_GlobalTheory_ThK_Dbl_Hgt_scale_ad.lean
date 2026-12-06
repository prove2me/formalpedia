-- Prove2me | Theorems.hex_e2.hex_23.Thm_GlobalTheory_ThK_Dbl_Hgt_scale_ad
-- name    : GlobalTheory.ThK.Dbl.Hgt.scale_ad
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:40:27.624998+00:00
-- url     : https://prove2.me/theorems/e2234c2a-acfe-53d0-bd12-36d5ca9d4c1b
-- title:
--   Hgt: scale ad
-- statement:
--   The Hgt construction uses the scale ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/CompactBound.lean#L90-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/CompactBound.lean#L90-L133

import Mathlib
import Definitions.hex_d7.hex_b6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtCount
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_00.hex_01.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaHeisenbergTranslatesSeparate
import Definitions.hex_9f.hex_b6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CompactBound
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Hgt
open scoped NNReal ENNReal TensorProduct Pointwise
open NumberField IsDedekindDomain MeasureTheory Topology GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.Dbl.Hgt.scale_ad (hF : IsTotallyReal F) {ρ : (AF F)ˣ} (r1 : ∀ w, ‖evInf F w ρ‖₊ = 2⁻¹) (r2 : ∀ v, evFin F v ρ = 1) {Ω : Set (AF F)}
    (hΩ : IsCompact Ω) : ∃ (i₀ : ℕ) (C : Set (AF F)), IsCompact C ∧ (∀ i m : ℕ, m ≤ 2 ^ i → m * ρ.1 ^ (2 * i) ∈ C) ∧
      ∀ u : (AE F E)ˣ, Algebra.norm (AF F) u.1 ∈ Ω → absE F E u ≤ 2 ^ i₀ ∧ ∀ j : ℕ, (1 / 2 : ℝ) ^ j ≤ absE F E u →
        ∃ m : ℕ, 0 < m ∧ m ≤ 2 ^ (j + i₀) ∧ ∃ x ∈ C, m * ρ.1 ^ (2 * (j + i₀)) = x * Algebra.norm (AF F) u.1 := by sorry
