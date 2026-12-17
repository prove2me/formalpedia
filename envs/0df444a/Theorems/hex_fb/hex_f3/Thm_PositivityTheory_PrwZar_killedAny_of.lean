-- Prove2me | Theorems.hex_fb.hex_f3.Thm_PositivityTheory_PrwZar_killedAny_of
-- name    : PositivityTheory.PrwZar.killedAny_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:08:12.14524+00:00
-- url     : https://prove2.me/theorems/fbf3c31a-47e0-5ce4-9076-100ba9c4e4eb
-- title:
--   Prw Zar: killed Any of
-- statement:
--   The Prw Zar construction uses the killed Any of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ZarhinTrick/KilledAnyOf.lean#L146-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ZarhinTrick/KilledAnyOf.lean#L146-L169

import Definitions.hex_c9.hex_df.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_QiDefs
import Definitions.hex_c4.hex_eb.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_QiCoreDefs
import Definitions.hex_be.hex_9d.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_QiPtsA
import Definitions.hex_79.hex_9f.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_KilledAnyOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open GlobalTheory.CechPic GlobalTheory.AbDual
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open TensorProduct
open PositivityTheory PositivityTheory.PrwZar
open GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Ar.GR QiP

theorem PositivityTheory.PrwZar.killedAny_of (hc : Qi.KilledCore) : KilledAny := by sorry
