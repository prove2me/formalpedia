-- Prove2me | Theorems.hex_e7.hex_4f.Thm_CrystallineSemistableComparison_Onto_relLiftOf_pf
-- name    : CrystallineSemistableComparison.Onto.relLiftOf_pf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T11:00:39.332863+00:00
-- url     : https://prove2.me/theorems/e74f006e-dd83-5ffe-b949-f507c4f2e85b
-- title:
--   Onto: rel Lift Of pf
-- statement:
--   The Onto construction uses the rel Lift Of pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/RelLiftOf.lean#L45-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/RelLiftOf.lean#L45-L91

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_fd.hex_6f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_RelLiftOf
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
open GlobalTheory.CatH (face toLast)
universe w v u
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open RelativeFormLift

theorem CrystallineSemistableComparison.Onto.relLiftOf_pf : RelLiftOf := by sorry
