-- Prove2me | Theorems.hex_e6.hex_82.Thm_GlobalTheory_IntChartCheck_isIntPS_iff
-- name    : GlobalTheory.IntChartCheck.isIntPS_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:37:43.618637+00:00
-- url     : https://prove2.me/theorems/e682a14b-777c-4e6d-8266-96ef04e506be
-- title:
--   Int Chart Check: is Int PS iff
-- statement:
--   The Int Chart Check construction uses the is Int PS iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/FlatGenInjective.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/FlatGenInjective.lean#L15-L22

import Mathlib
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_63.hex_60.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_FlatGenInjective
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
open GlobalTheory GlobalTheory.IntChartCheck
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.IntChartCheck.isIntPS_iff (T : CDVR) {n d : ℕ} (f : Germ.PS T.Fr n d) :
    IsIntPS T f ↔ ∃ g : Germ.PS T.V n d, f = MvPowerSeries.map (algebraMap T.V T.Fr) g := by sorry
