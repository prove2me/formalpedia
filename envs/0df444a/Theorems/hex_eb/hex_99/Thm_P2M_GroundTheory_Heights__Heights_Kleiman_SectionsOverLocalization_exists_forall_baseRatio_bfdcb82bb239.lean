-- Prove2me | Theorems.hex_eb.hex_99.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_forall_baseRatio_bfdcb82bb239
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_forall_baseRatio_bfdcb82bb239
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:33:31.033652+00:00
-- url     : https://prove2.me/theorems/eb9963e5-187b-5d3c-99fe-3c88d2ead0aa
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists forall base Ratio bfdcb82bb239: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists forall base
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists forall base Ratio bfdcb82bb239 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists forall base Ratio bfdcb82bb239 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PChartSecMul.lean#L66-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PChartSecMul.lean#L66-L84

import Mathlib
import Definitions.hex_47.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerAlt
import Definitions.hex_2c.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PBundlePair
import Definitions.hex_f5.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PChartSecMul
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
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
  [Algebra S Ω]
omit [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_forall_baseRatio_bfdcb82bb239 [∀ k, Fintype (ι k)] (y : (Σ k, ι k) → Ω) (k₀ : K) {N : ℕ}
    {e : ι k₀ ≃ Fin (N + 1)} (I : Kleiman.Chart (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm)) (w : (∀ k, ι k) → Ω)
    (h : ∀ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) →
      ∃ n : ℕ, baseRatio y k₀ I c ^ n * w c ∈ chartRingOver S y c) :
    ∃ n : ℕ, ∀ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) →
      baseRatio y k₀ I c ^ n * w c ∈ chartRingOver S y c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«exists_forall_baseRatio» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_forall_baseRatio_bfdcb82bb239
