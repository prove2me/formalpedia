-- Prove2me | Theorems.hex_e1.hex_62.Thm_GlobalTheory_T_level_system_transition_isDPMorphism
-- name    : GlobalTheory.T.level_system_transition_isDPMorphism
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:38:16.569795+00:00
-- url     : https://prove2.me/theorems/e162315d-8af5-5051-ba86-ca4f530f8603
-- title:
--   T: level system transition is DPMorphism
-- statement:
--   The T construction uses the level system transition is DPMorphism property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelSystemTransitionIsDPMorphismStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelSystemTransitionIsDPMorphismStatement.lean#L6-L7

import Mathlib
import Definitions.hex_50.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelSystemTransitionIsDPMorphism
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_a8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelSystemTransitionIsDPMorphismStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.level_system_transition_isDPMorphism : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ} (h : LevHyp l K M), ∀ m, IsDPMorphism ((levSys h).L (m + 1)).γ ((levSys h).L m).γ ((levSys h).dA m) := by sorry
