-- Prove2me | Theorems.hex_e4.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_satIdeal_isHomogeneous_0c2a8f7b1df2
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_satIdeal_isHomogeneous_0c2a8f7b1df2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:35:00.421904+00:00
-- url     : https://prove2.me/theorems/e4dc3ed6-bb91-5d8b-8431-9cd209a4e792
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sat Ideal is Homogeneous 0c2a8f7b1df2: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sat Ideal is Homoge
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sat Ideal is Homogeneous 0c2a8f7b1df2 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sat Ideal is Homogeneous 0c2a8f7b1df2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AevalEqZeroOfMemSatIdealModel.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AevalEqZeroOfMemSatIdealModel.lean#L68-L70

import Mathlib
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase
import Definitions.hex_a0.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AevalEqZeroOfMemSatIdealModel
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver mIdealOver)
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver IsMultiHomog)
noncomputable section
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [Algebra S Ω] {y : (Σ k, ι k) → Ω} {k₀ : K} {N : ℕ} {e : ι k₀ ≃ Fin (N + 1)}
  {J : Ideal (MRingOver S ι)}
attribute [local instance] MvPolynomial.gradedAlgebra

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_satIdeal_isHomogeneous_0c2a8f7b1df2 :
    (satIdeal S y k₀ e J).IsHomogeneous (homogeneousSubmodule (Fin (N + 1)) S) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«satIdeal_isHomogeneous» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_satIdeal_isHomogeneous_0c2a8f7b1df2
