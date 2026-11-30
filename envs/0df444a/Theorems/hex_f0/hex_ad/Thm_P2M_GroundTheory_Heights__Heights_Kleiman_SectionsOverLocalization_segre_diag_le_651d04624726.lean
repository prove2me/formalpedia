-- Prove2me | Theorems.hex_f0.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segre_diag_le_651d04624726
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segre_diag_le_651d04624726
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:24:29.121347+00:00
-- url     : https://prove2.me/theorems/f0ad3c5b-9363-5388-88f6-2ee2e2c2b4bb
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre diag le 651d04624726: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre diag le 651d04624726
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre diag le 651d04624726 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre diag le 651d04624726 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSegreBase.lean#L108-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSegreBase.lean#L108-L113

import Mathlib
import Definitions.hex_e9.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreJoin
import Definitions.hex_14.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (joinVec joinChart oneBlock pullDeg locIn modelPts)
open GroundTheory.Heights₂.Heights.NumbersDVR (segreVec)
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type}
  {Ω : Type} [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segre_diag_le_651d04624726 (c : ∀ k, ι k) :
    chartRingOver S (segreJoin y) (segreChart c c) ≤ chartRingOver S y c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«segre_diag_le» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segre_diag_le_651d04624726
