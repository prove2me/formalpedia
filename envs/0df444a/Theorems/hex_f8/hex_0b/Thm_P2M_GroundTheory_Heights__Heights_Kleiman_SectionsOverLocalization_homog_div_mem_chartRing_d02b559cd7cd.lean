-- Prove2me | Theorems.hex_f8.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_homog_div_mem_chartRing_d02b559cd7cd
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_homog_div_mem_chartRing_d02b559cd7cd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:33:27.405064+00:00
-- url     : https://prove2.me/theorems/f80b7edd-dec8-5fa0-a1fe-a6f704fbf327
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization homog div mem chart Ring d02b559cd7cd: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization homog div mem chart
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization homog div mem chart Ring d02b559cd7cd construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization homog div mem chart Ring d02b559cd7cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PChartSecGen.lean#L88-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PChartSecGen.lean#L88-L93

import Mathlib
import Definitions.hex_2c.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PBundlePair
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_b8.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PChartSecGen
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_homog_div_mem_chartRing_d02b559cd7cd (x : Fin (N + 1) → Ω) {g : Kleiman.Poly S N} {m : ℕ}
    (hg : g.IsHomogeneous m) (i : Fin (N + 1)) :
    aeval x g / x i ^ m ∈ ReciprocityTheory.ChartRestriction.G.Geo.chartRing S x i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«homog_div_mem_chartRing» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_homog_div_mem_chartRing_d02b559cd7cd
