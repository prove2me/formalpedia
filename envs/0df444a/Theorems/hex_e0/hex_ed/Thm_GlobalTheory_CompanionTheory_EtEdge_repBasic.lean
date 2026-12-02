-- Prove2me | Theorems.hex_e0.hex_ed.Thm_GlobalTheory_CompanionTheory_EtEdge_repBasic
-- name    : GlobalTheory.CompanionTheory.EtEdge.repBasic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:27:18.56859+00:00
-- url     : https://prove2.me/theorems/e0ed8fbb-6190-5a60-9229-85092b82bd25
-- title:
--   Et Edge: rep Basic
-- statement:
--   The Et Edge construction uses the rep Basic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RepBasic.lean#L10-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RepBasic.lean#L10-L40

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_de.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EtEdge

theorem GlobalTheory.CompanionTheory.EtEdge.repBasic : CrystallineSemistableComparison.E.EvExt → CrystallineSemistableComparison.E.EvNat → CrystallineSemistableComparison.E.InSch → CrystallineSemistableComparison.E.RepBasic := by sorry
