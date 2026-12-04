-- Prove2me | Theorems.hex_e5.hex_07.Thm_GlobalTheory_CompanionTheory_LatLevels_toB_surjective
-- name    : GlobalTheory.CompanionTheory.LatLevels.toB_surjective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:21:55.370804+00:00
-- url     : https://prove2.me/theorems/e5072abe-52ea-5b88-b15f-96c9481f800b
-- title:
--   Lat Levels: to B surjective
-- statement:
--   The Lat Levels construction uses the to B surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelToBSurjective.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelToBSurjective.lean#L16-L21

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_8e.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelToBSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatLevels

theorem GlobalTheory.CompanionTheory.LatLevels.toB_surjective {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ}
    (h : LevHyp l K M) (k : ℕ) : Function.Surjective (lev h k).toB := by sorry
