-- Prove2me | Theorems.hex_fd.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_one_le_weight_f09b9fee5c9a
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_one_le_weight_f09b9fee5c9a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:32:44.05558+00:00
-- url     : https://prove2.me/theorems/fd7eff6a-b5c4-5303-a254-c75a08689e8c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num one le weight f09b9fee5c9a: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num one le wei
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num one le weight f09b9fee5c9a construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num one le weight f09b9fee5c9a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfWeight.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfWeight.lean#L24-L27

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_one_le_weight_f09b9fee5c9a {a : (Σ k, ι k) →₀ ℕ} {v : Σ k, ι k} (hv : a v ≠ 0) :
    1 ≤ Finsupp.weight (NumbersDVR.blockWeight ι) a v.1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«SegreNum».«one_le_weight» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_one_le_weight_f09b9fee5c9a
