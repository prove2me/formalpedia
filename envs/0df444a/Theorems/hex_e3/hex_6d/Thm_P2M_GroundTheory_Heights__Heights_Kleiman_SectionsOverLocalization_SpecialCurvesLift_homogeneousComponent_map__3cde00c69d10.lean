-- Prove2me | Theorems.hex_e3.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesLift_homogeneousComponent_map__3cde00c69d10
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesLift_homogeneousComponent_map__3cde00c69d10
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:13:40.598151+00:00
-- url     : https://prove2.me/theorems/e36dd19c-8e78-515e-b29a-c6ef5f4bb53e
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Special Curves Lift homogeneous Component map  3cde00c69d10: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localizati
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Special Curves Lift homogeneous Component map  3cde00c69d10 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Special Curves Lift homogeneous Component map  3cde00c69d10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSpecialCurvesLift.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSpecialCurvesLift.lean#L19-L24

import Mathlib
import Definitions.hex_40.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastAlt
import Definitions.hex_d3.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemMIdealOverIff
import Definitions.hex_b1.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinRestrictionPoints
import Definitions.hex_ae.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationPoint
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_63.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSpecialCurvesLift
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver)
open IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts ResField)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SpecialCurvesLift

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesLift_homogeneousComponent_map__3cde00c69d10 {σ R R' : Type*} [CommSemiring R] [CommSemiring R'] (f : R →+* R')
    (d : ℕ) (p : MvPolynomial σ R) :
    homogeneousComponent d (map f p) = map f (homogeneousComponent d p) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«SpecialCurvesLift».«homogeneousComponent_map'» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesLift_homogeneousComponent_map__3cde00c69d10
