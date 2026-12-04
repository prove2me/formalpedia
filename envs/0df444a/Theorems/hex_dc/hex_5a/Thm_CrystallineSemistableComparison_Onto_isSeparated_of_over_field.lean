-- Prove2me | Theorems.hex_dc.hex_5a.Thm_CrystallineSemistableComparison_Onto_isSeparated_of_over_field
-- name    : CrystallineSemistableComparison.Onto.isSeparated_of_over_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:20:46.944657+00:00
-- url     : https://prove2.me/theorems/dc5a2dcc-1391-5b70-81f5-1feb3eed49d7
-- title:
--   Onto: is Separated of over field
-- statement:
--   The Onto construction uses the is Separated of over field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/DivisorCoverOfChartLaws.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/DivisorCoverOfChartLaws.lean#L45-L47

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_88.hex_3a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_DivisorCoverOfChartLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT

theorem CrystallineSemistableComparison.Onto.isSeparated_of_over_field {K : Type} [Field K] {Y : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of K)) [IsSeparated p] :
    Y.IsSeparated := by sorry
