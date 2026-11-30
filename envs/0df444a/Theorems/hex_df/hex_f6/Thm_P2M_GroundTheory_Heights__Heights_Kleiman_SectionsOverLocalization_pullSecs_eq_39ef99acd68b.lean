-- Prove2me | Theorems.hex_df.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pullSecs_eq_39ef99acd68b
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pullSecs_eq_39ef99acd68b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:34:55.740128+00:00
-- url     : https://prove2.me/theorems/dff600c3-71b2-5753-8e5e-bcd27ffe5d8c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization pull Secs eq 39ef99acd68b: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization pull Secs eq 39ef99acd68b
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization pull Secs eq 39ef99acd68b construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization pull Secs eq 39ef99acd68b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L548-L648
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L548-L648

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pullSecs_eq_39ef99acd68b (Q : Kleiman.LineBundle S x) (n : ℤ) (s : Fin m → Ω) (hgen : IsGraphGen Q n s) :
    Kleiman.pullSecs x' Q.toSubSystem =
      secOver S (IndefiniteRowSideFullHecke.Kleiman2.joinVec (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (graphVec x s))
        (IndefiniteRowSideFullHecke.Kleiman2.pullDeg (graphDeg n)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«pullSecs_eq» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pullSecs_eq_39ef99acd68b
