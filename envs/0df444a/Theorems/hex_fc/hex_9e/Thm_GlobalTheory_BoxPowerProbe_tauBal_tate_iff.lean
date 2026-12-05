-- Prove2me | Theorems.hex_fc.hex_9e.Thm_GlobalTheory_BoxPowerProbe_tauBal_tate_iff
-- name    : GlobalTheory.BoxPowerProbe.tauBal_tate_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:22:03.578279+00:00
-- url     : https://prove2.me/theorems/fc9edc41-b778-52ea-bcec-c2a81ffd8446
-- title:
--   Box Power Probe: tau Bal tate iff
-- statement:
--   The Box Power Probe construction uses the tau Bal tate iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/ConclusionNotEmpty.lean#L103-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/ConclusionNotEmpty.lean#L103-L113

import Mathlib
import Definitions.hex_f6.hex_82.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GPowPf
import Definitions.hex_7b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerRosatiTauBalAction
import Definitions.hex_2a.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PremisesMetRankOne
import Definitions.hex_5c.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_InhTate
import Definitions.hex_e6.hex_eb.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ConclusionNotEmpty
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Out.InhTate
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BoxPowerProbe

theorem GlobalTheory.BoxPowerProbe.tauBal_tate_iff (a a' : ℤ → ℤ) :
    tatePre.TauBal (𝟙 _) (𝟙 _) a a' ↔ ∀ y y', a y * y' = y * a' y' := by sorry
