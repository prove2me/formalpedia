-- Prove2me | Theorems.hex_e2.hex_26.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ofSecond_sub_single_98658a9c018f
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ofSecond_sub_single_98658a9c018f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:37:01.134153+00:00
-- url     : https://prove2.me/theorems/e22672a8-bbf5-4df2-91fa-4eaf55d71480
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization of Second sub single 98658a9c018f: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization of Second sub single 98
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization of Second sub single 98658a9c018f construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization of Second sub single 98658a9c018f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockBase.lean#L350-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockBase.lean#L350-L355

import Mathlib
import Definitions.hex_47.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerAlt
import Definitions.hex_bf.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
import Definitions.hex_73.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqBundle
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra S Ω]
variable (y : (Σ k, ι k) → Ω) (k₀ : K) {N : ℕ} (e : ι k₀ ≃ Fin (N + 1))
variable {y k₀ e}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ofSecond_sub_single_98658a9c018f {x : Fin (N + 1) → Ω} (Q' : IndefiniteRowSideFullHecke.Kleiman.LineBundle (S := S) x)
    {i : Fin (N + 1)} (h : x i ≠ 0) (z : Ω) :
    z ∈ (TranslateEq.ofSecond Q').sub (Kleiman.singleChart h) ↔ z ∈ Q'.lat i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«ofSecond_sub_single» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ofSecond_sub_single_98658a9c018f
