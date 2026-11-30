-- Prove2me | Theorems.hex_de.hex_22.Thm_P2M_PositivityTheory_HtPt_Ml_spMap_comp__9e5e8add7416
-- name    : P2M_PositivityTheory_HtPt_Ml_spMap_comp__9e5e8add7416
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:44:30.553856+00:00
-- url     : https://prove2.me/theorems/de22486b-4268-51d2-bd8c-3f52b4d79bdc
-- title:
--   P2 M Positivity Theory Ht Pt Ml sp Map comp  9e5e8add7416: P2 M Positivity Theory Ht Pt Ml sp Map comp  9e5e8add7416
-- statement:
--   The P2 M Positivity Theory Ht Pt Ml sp Map comp  9e5e8add7416 construction uses the P2 M Positivity Theory Ht Pt Ml sp Map comp  9e5e8add7416 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MlLift.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MlLift.lean#L14-L17

import Mathlib
import Definitions.hex_87.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrData
import Definitions.hex_62.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_WchartLePreimage
import Definitions.hex_59.hex_b5.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenOfFibreId
import Definitions.hex_64.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InjectiveOfApplyEqGenericPoint
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_7d.hex_dc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MlLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.M0
open scoped CategoryTheory.Obj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ml

theorem P2M_PositivityTheory_HtPt_Ml_spMap_comp__9e5e8add7416 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T) :
    spMap g ≫ spMap f = spMap (g.comp f) := by sorry

alias «PositivityTheory».«HtPt».«Ml».«spMap_comp'» := P2M_PositivityTheory_HtPt_Ml_spMap_comp__9e5e8add7416
