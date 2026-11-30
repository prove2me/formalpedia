-- Prove2me | Theorems.hex_f9.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locGen_of_isDomination_98a5f305f879
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locGen_of_isDomination_98a5f305f879
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:34:13.917032+00:00
-- url     : https://prove2.me/theorems/f93f2f6f-2b5c-5041-971d-414035394d23
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc Gen of is Domination 98a5f305f879: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc Gen of is Domin
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc Gen of is Domination 98a5f305f879 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc Gen of is Domination 98a5f305f879 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L189-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L189-L213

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locGen_of_isDomination_98a5f305f879 {x : Fin (N + 1) → Ω} {x' : Fin (N' + 1) → Ω}
    (hd : Kleiman.IsDomination S x x') : LocGen S x x' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«locGen_of_isDomination» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locGen_of_isDomination_98a5f305f879
