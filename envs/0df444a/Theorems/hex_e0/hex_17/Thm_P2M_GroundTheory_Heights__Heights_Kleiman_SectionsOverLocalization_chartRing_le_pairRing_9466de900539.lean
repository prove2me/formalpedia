-- Prove2me | Theorems.hex_e0.hex_17.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRing_le_pairRing_9466de900539
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRing_le_pairRing_9466de900539
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:52:03.556562+00:00
-- url     : https://prove2.me/theorems/e0178c4a-3bf3-5894-910c-47ffaf84248b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Ring le pair Ring 9466de900539: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Ring le pair R
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Ring le pair Ring 9466de900539 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Ring le pair Ring 9466de900539 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L411-L416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L411-L416

import Mathlib
import Definitions.hex_c6.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTer
import Definitions.hex_db.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqAmple
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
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
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
variable {N N' m : ℕ}
variable {x' : Fin (N' + 1) → Ω} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRing_le_pairRing_9466de900539 (i' : Fin (N' + 1)) {i : Fin (N + 1)} (hi : x i ≠ 0) :
    Kleiman.chartRing S x (Kleiman.singleChart hi) ≤ pairRing S x' x i' i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«chartRing_le_pairRing» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRing_le_pairRing_9466de900539
