-- Prove2me | Theorems.hex_f8.hex_39.Thm_P2M_PositivityTheory_ResPlug_BlowupCentre___appLE_top_eq_topIso_inv_dc43e0a01b46
-- name    : P2M_PositivityTheory_ResPlug_BlowupCentre___appLE_top_eq_topIso_inv_dc43e0a01b46
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:52:01.554477+00:00
-- url     : https://prove2.me/theorems/f83900be-3abd-51de-98b2-99cb7d35e94e
-- title:
--   P2 M Positivity Theory Res Plug Blowup Centre   app LE top eq top Iso inv dc43e0a01b46: P2 M Positivity Theory Res Plug Blowup Centre   app LE top eq top Iso inv dc43e0a01b46
-- statement:
--   The P2 M Positivity Theory Res Plug Blowup Centre   app LE top eq top Iso inv dc43e0a01b46 construction uses the P2 M Positivity Theory Res Plug Blowup Centre   app LE top eq top Iso inv dc43e0a01b46 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ResolutionCharZero/ExistsFinsetComapProdIdealEqSpanProdCoord.lean#L147-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ResolutionCharZero/ExistsFinsetComapProdIdealEqSpanProdCoord.lean#L147-L150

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

theorem P2M_PositivityTheory_ResPlug_BlowupCentre___appLE_top_eq_topIso_inv_dc43e0a01b46 {Y : Scheme.{u}} (V : Y.Opens) :
    V.ι.appLE V ⊤ (_root_.PositivityTheory.ResPlug.BlowupCentre.top_le_ι_preimage_self V) = V.topIso.inv := by sorry

alias «PositivityTheory».«ResPlug».«BlowupCentre».«ι_appLE_top_eq_topIso_inv» := P2M_PositivityTheory_ResPlug_BlowupCentre___appLE_top_eq_topIso_inv_dc43e0a01b46
