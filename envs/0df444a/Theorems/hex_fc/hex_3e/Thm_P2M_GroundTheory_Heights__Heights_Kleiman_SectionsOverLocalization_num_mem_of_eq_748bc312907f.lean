-- Prove2me | Theorems.hex_fc.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_num_mem_of_eq_748bc312907f
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_num_mem_of_eq_748bc312907f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:35:57.605432+00:00
-- url     : https://prove2.me/theorems/fc3e44f9-5396-4511-929f-42a0dd71b003
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization num mem of eq 748bc312907f: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization num mem of eq 748bc312907f
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization num mem of eq 748bc312907f construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization num mem of eq 748bc312907f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L255-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L255-L265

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
variable {N N' : ℕ}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_num_mem_of_eq_748bc312907f {B : Subalgebra S Ω} {p : Ideal B} [hp : p.IsPrime] {a b a' b' : B} (hb : b ∉ p)
    (hb' : b' ∉ p) (h : (a : Ω) / b = a' / b') (ha : a ∈ p) : a' ∈ p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«num_mem_of_eq» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_num_mem_of_eq_748bc312907f
