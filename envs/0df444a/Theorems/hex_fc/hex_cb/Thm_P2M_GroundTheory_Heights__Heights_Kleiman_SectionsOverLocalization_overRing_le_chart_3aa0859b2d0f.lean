-- Prove2me | Theorems.hex_fc.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_overRing_le_chart_3aa0859b2d0f
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_overRing_le_chart_3aa0859b2d0f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:48:17.372836+00:00
-- url     : https://prove2.me/theorems/fccbc80a-2771-57d4-9f76-8f7b9c1549f5
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization over Ring le chart 3aa0859b2d0f: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization over Ring le chart 3aa085
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization over Ring le chart 3aa0859b2d0f construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization over Ring le chart 3aa0859b2d0f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemSpanOfMemIdealMod.lean#L150-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemSpanOfMemIdealMod.lean#L150-L155

import Mathlib
import Definitions.hex_1c.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_Hyps
import Definitions.hex_e2.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsTer
import Definitions.hex_cd.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsBis
import Definitions.hex_35.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsAlt
import Definitions.hex_1a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemSpanOfMemIdealMod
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
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver mIdealOver cechZc quotPart cechMap)
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver IsMultiHomogIdeal)
noncomputable section
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [Algebra S Ω] {y : (Σ k, ι k) → Ω} {k₀ : K} {N : ℕ} {e : ι k₀ ≃ Fin (N + 1)}
omit [Fintype K] [DecidableEq K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_overRing_le_chart_3aa0859b2d0f (d : ∀ k, ι k) (I : Kleiman.Chart (baseVec y k₀ e)) {i : Fin (N + 1)} (hi : i ∈ I.1) :
    overRing (S := S) y k₀ e d i ≤ chartRingOver S y d ⊔ Kleiman.chartRing S (baseVec y k₀ e) I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«overRing_le_chart» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_overRing_le_chart_3aa0859b2d0f
