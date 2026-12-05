-- Prove2me | Theorems.hex_f6.hex_74.Thm_CrystallineSemistableComparison_Onto_rank_equality
-- name    : CrystallineSemistableComparison.Onto.rank_equality
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:48:23.77657+00:00
-- url     : https://prove2.me/theorems/f674a837-2e6c-56f5-965e-06cdf6208de2
-- title:
--   Onto: rank equality
-- statement:
--   The Onto construction uses the rank equality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CupSurjectivity/HodgeTateDimensionEquality.lean#L14-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CupSurjectivity/HodgeTateDimensionEquality.lean#L14-L113

import Definitions.hex_ea.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_HodgeTateSurjectivePositiveDim
import Definitions.hex_dc.hex_91.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_HodgeTateDimensionEquality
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT

theorem CrystallineSemistableComparison.Onto.rank_equality : HodgeTateDimensionEquality := by sorry
