-- Prove2me | Theorems.hex_df.hex_24.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_peel_6cfeec2f25b4
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_peel_6cfeec2f25b4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:43:15.984648+00:00
-- url     : https://prove2.me/theorems/df242f68-2d62-501a-8919-145c63d7881c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num peel 6cfeec2f25b4: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num peel 6cfeec2f25b4
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num peel 6cfeec2f25b4 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num peel 6cfeec2f25b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfWeight.lean#L50-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfWeight.lean#L50-L60

import Mathlib
import Definitions.hex_a3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailExtra
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_12.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsNeZeroOfWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial Filter
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
variable {F : Type} [Field F] {K : Type} [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
  [Algebra F Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_peel_6cfeec2f25b4 {a : (Σ k, ι k) →₀ ℕ} {d : K → ℕ} {k : K}
    (h : Finsupp.weight (NumbersDVR.blockWeight ι) a = d + Pi.single k 1) :
    ∃ i, ∃ a' : (Σ k, ι k) →₀ ℕ, a = a' + Finsupp.single ⟨k, i⟩ 1 ∧
      Finsupp.weight (NumbersDVR.blockWeight ι) a' = d := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«SegreNum».«peel» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_peel_6cfeec2f25b4
