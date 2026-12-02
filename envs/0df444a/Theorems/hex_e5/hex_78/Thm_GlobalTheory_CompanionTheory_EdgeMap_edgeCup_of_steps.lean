-- Prove2me | Theorems.hex_e5.hex_78.Thm_GlobalTheory_CompanionTheory_EdgeMap_edgeCup_of_steps
-- name    : GlobalTheory.CompanionTheory.EdgeMap.edgeCup_of_steps
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:27:16.749449+00:00
-- url     : https://prove2.me/theorems/e578b225-f2b0-5fd9-8b87-b4ca2342c295
-- title:
--   Edge Map: edge Cup of steps
-- statement:
--   The Edge Map construction uses the edge Cup of steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EdgeCupOfSteps.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EdgeCupOfSteps.lean#L8-L18

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_18.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EdgeCupOfSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EdgeMap

theorem GlobalTheory.CompanionTheory.EdgeMap.edgeCup_of_steps : CrystallineSemistableComparison.E.CupCls → CrystallineSemistableComparison.E.StTop → CrystallineSemistableComparison.E.StCupA → CrystallineSemistableComparison.E.StCupB → CrystallineSemistableComparison.E.EdgeCup := by sorry
