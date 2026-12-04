-- Prove2me | Theorems.hex_e0.hex_43.Thm_P2M_PositivityTheory_ResPlug_BlowupCentre___appLE_top_bijective_c586824b2764
-- name    : P2M_PositivityTheory_ResPlug_BlowupCentre___appLE_top_bijective_c586824b2764
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:51:39.110413+00:00
-- url     : https://prove2.me/theorems/e043ce60-0310-5f23-b0b0-1d6bb85fe3e3
-- title:
--   P2 M Positivity Theory Res Plug Blowup Centre   app LE top bijective c586824b2764: P2 M Positivity Theory Res Plug Blowup Centre   app LE top bijective c586824b2764
-- statement:
--   The P2 M Positivity Theory Res Plug Blowup Centre   app LE top bijective c586824b2764 construction uses the P2 M Positivity Theory Res Plug Blowup Centre   app LE top bijective c586824b2764 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ResolutionCharZero/ExistsFinsetComapProdIdealEqSpanProdCoord.lean#L152-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ResolutionCharZero/ExistsFinsetComapProdIdealEqSpanProdCoord.lean#L152-L156

import Mathlib
import Definitions.hex_1d.hex_3b.Def_Development_ResolutionOfSingularities_Statements
import Definitions.hex_fe.hex_90.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsClopen
import Definitions.hex_85.hex_ae.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsChartNormalization
import Definitions.hex_05.hex_79.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NotSubsetOfDenseCompl_8b1e5979a66a1baf
import Definitions.hex_09.hex_a3.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_ExistsFinsetComapProdIdealEqSpanProdCoord
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open PositivityTheory PositivityTheory.ResPlug PositivityTheory.ResPlug.BlowupCentre
open FunctorialResolution FunctorialResolution.EmbeddedResolution

theorem P2M_PositivityTheory_ResPlug_BlowupCentre___appLE_top_bijective_c586824b2764 {Y : Scheme.{u}} (V : Y.Opens) :
    Function.Injective (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (_root_.PositivityTheory.ResPlug.BlowupCentre.top_le_ι_preimage_self V))) ∧
      Function.Surjective (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (_root_.PositivityTheory.ResPlug.BlowupCentre.top_le_ι_preimage_self V))) := by sorry

alias «PositivityTheory».«ResPlug».«BlowupCentre».«ι_appLE_top_bijective» := P2M_PositivityTheory_ResPlug_BlowupCentre___appLE_top_bijective_c586824b2764
